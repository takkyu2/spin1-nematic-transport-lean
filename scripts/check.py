#!/usr/bin/env python3
"""Build and audit the proof once, or verify the research input manifest offline."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ.get("JOBS", "4"))
LAST = Path(".lake/verified-transport.json")
AX = ["propext", "Classical.choice", "Quot.sound"]
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PUBLICATION = Path("Solution.lean")
GOALS = [
    ("Nematic.model_faithfulness", "ModelFaithfulness", PUBLICATION),
    ("Nematic.nonvacuity", "Nonvacuity", PUBLICATION),
    ("Nematic.periodic", "Periodic", PUBLICATION),
    ("Nematic.bragg_intensity", "BraggIntensity", PUBLICATION),
    ("Nematic.optical_formula", "Response.OpticalFormula", PUBLICATION),
    ("Nematic.transport", "Response.Transport", PUBLICATION),
    ("Nematic.pair_transport", "PairTransport", PUBLICATION),
    ("Nematic.spin_decay", "Velocity.SpinDecay", PUBLICATION),
    ("Nematic.directional_decay", "Velocity.DirectionalDecay", PUBLICATION),
    ("Nematic.loop_identities", "Loops.LoopIdentities", PUBLICATION),
    ("Nematic.order_half", "EndpointOrder", PUBLICATION),
    ("Nematic.order_terminal", "TerminalOrder", PUBLICATION),
    ("Nematic.component_intensity", "ComponentIntensity", PUBLICATION),
    ("Nematic.broad_order", "BroadOrder", PUBLICATION),
    ("Nematic.refined_order", "RefinedOrder", PUBLICATION),
    ("Nematic.observable_bounds", "ObservableBounds", PUBLICATION),
    ("Nematic.slice_tail", "SliceTail", PUBLICATION),
    ("Nematic.large_slice", "LargeSlice", PUBLICATION),
]
TARGETS = [name for name, _, _ in GOALS]
STATEMENTS = [f"theorem {name.split('.')[1]} : {prop} := by sorry" for name, prop, _ in GOALS]
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
                 r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|(?<!\.)partial|"
                 r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(file):
    return Path(file).read_text(encoding="utf-8")


def imports(code):
    return re.findall(r"^(?:public )?import (\S+)", code, re.M)


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def check_metadata(cfg):
    """Check the Palomar person records and our fixed CFF layout without a YAML dependency."""
    meta = load_json("formalization.yaml")
    project = meta["project"]
    person = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
    require(meta["version"] == "v0.4" and project["license"] == "Apache-2.0"
            and project["authors"] == [person]
            and project["responsible_maintainers"] == [person["name"]], "Unexpected project metadata")
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Comparator target mismatch")
    require(len(meta["automation"]["methods"]) >= 1
            and meta["automation"]["methods"][0]["method"] == "agent"
            and meta["automation"]["methods"][0]["framework"] == "OpenAI Codex",
            "Unexpected automation metadata")
    adapted, *papers = meta["sources"]
    require(adapted["type"] == "software" and adapted["relationship"] == "adapts"
            and adapted["authors"] == [person] and adapted["id"] and adapted["location"],
            "Invalid adapted provenance")
    require(all(
        ref["relationship"] == "background" and ref["type"] == "paper" and ref["id"]
        and ref["authors"] and all(isinstance(a, dict) and a.get("name") for a in ref["authors"])
        for ref in papers), "Invalid background citation")
    require(all(r["id"] and r["relationship"] for r in meta["related_formalizations"]),
            "Missing Lean provenance")
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    status = meta["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX,
            "Proof metadata mismatch")
    results = status["main_results"]
    require(len(results) == len(GOALS), "Wrong number of main results")
    for result, (name, _, path) in zip(results, GOALS):
        require(result["declaration"] == name and result["file"] == str(path)
                and result["comparator_config"] == "comparator.json"
                and result["sorry_count"] == 0 and result["axioms"] == AX
                and result["literature_dependencies"] == [], f"Result metadata mismatch for {name}")
    given, family = person["name"].split()
    header, _, keywords = read("CITATION.cff").partition("keywords:\n")
    require(header.splitlines() == [
        "cff-version: 1.2.0",
        'message: "If you use this Lean 4 formalization, please cite it using these metadata."',
        f'title: "{project["name"]} (Lean 4 Formalization)"',
        "type: software", "authors:", f"  - family-names: {family}", f"    given-names: {given}",
        f'    orcid: "https://orcid.org/{person["orcid"]}"',
        f'license: {project["license"]}'], "CITATION.cff does not match formalization.yaml")
    terms = keywords.splitlines()
    require(all(t.startswith("  - ") and t[4:].strip() for t in terms)
            and {"  - Lean 4", "  - quantum nematic order", "  - square lattice"} <= set(terms),
            "Invalid citation keywords")


def release_files():
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git", ".scratch"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(filenames):
            if name == ".git":
                continue
            path = Path(folder, name)
            require(path.is_file() and not path.is_symlink(), f"Unexpected file type at {path}")
            yield path


def audit():
    require(1 <= JOBS <= 4, "Invalid number of workers")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0,"), version)
    print(version, flush=True)
    require("commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Unexpected Lean revision")
    require(hashlib.sha256(Path("lakefile.toml").read_bytes()).hexdigest() ==
            "9e1411db47ae976a167751f536541fe51c31eaf5fa23a29ad6ee0a4c174b5612",
            "Unexpected build settings")
    require(hashlib.sha256(Path("lake-manifest.json").read_bytes()).hexdigest() ==
            "896850b51d2fe1f719e3742175e75153e636a3cf673e3a1fc740542a314946c9",
            "Unexpected package manifest")
    deps = load_json("lake-manifest.json")["packages"]
    require([(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"] ==
            [("v4.36.0", REV)], "Unexpected Mathlib revision")
    for dep in deps:
        root = Path(".lake/packages", dep["name"])
        actual = subprocess.check_output(["git", "--no-optional-locks", "-C", root, "rev-parse", "HEAD"], text=True)
        require(actual.strip() == dep["rev"], f"Wrong revision in {root}")
        subprocess.run(["git", "--no-optional-locks", "-C", root, "diff", "--quiet", "HEAD", "--"], check=True)
        extra = subprocess.check_output(["git", "--no-optional-locks", "-C", root, "ls-files", "--others",
                                         "--exclude-standard", "--", "*.lean"])
        require(not extra, f"Untracked Lean sources in {root}")
    cfg = load_json("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    spec = read("Challenge.lean")
    require(len(spec.splitlines()) <= 1000 and Path("Challenge.lean").stat().st_size <= 102400,
            "Challenge too large")
    require(spec.startswith("module\n\npublic import Mathlib\n\n") and imports(spec) == ["Mathlib"],
            "Unexpected challenge imports")
    require(re.findall(r"^theorem .*", spec, re.M) == STATEMENTS and spec.count("sorry") == len(GOALS),
            "Only the independent statements may contain placeholders")
    solution = read("Solution.lean")
    inventory = ["Nematic." + t for t in re.findall(r"^theorem\s+(\w+)", solution, re.M)]
    for (name, prop, path), statement in zip(GOALS, STATEMENTS):
        require(read(path).count(statement.removesuffix(" by sorry")) == 1,
                f"Missing unconditional proof of {name} : {prop}")
    require(inventory == TARGETS and len(set(inventory)) == len(inventory), "Invalid solution inventory")
    require(re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M) == inventory,
            "Update Axioms.lean")
    nodes = [Path("Challenge.lean"), Path("Solution.lean"), *sorted(Path("Nematic").rglob("*.lean"))]
    files = [*nodes, Path("Axioms.lean"), Path("scripts/Interface.lean")]
    actual = set()
    total = 0
    sizes = {"comparator.json": 2**20, "lakefile.toml": 2**20, "lakefile.lean": 2**20,
             "LICENSE": 2**20, "formalization.yaml": 256 * 1024}
    require(Path("lakefile.toml").is_file() and not Path("lakefile.lean").exists(),
            "Expected only lakefile.toml")
    require(hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "Unexpected Apache-2.0 text")
    check_metadata(cfg)
    for path in release_files():
        size = path.stat().st_size
        if path.name in sizes or path.name.startswith("lakefile."):
            require(size <= sizes.get(path.name, 2**20), f"Oversized {path}")
        total += size
        if path.suffix == ".lean":
            actual.add(path)
    print(f"Project size {total} bytes, {len(actual)} Lean files.", flush=True)
    require(total <= 500 * 2**20, "Project exceeds repository limit")
    require(actual == set(files), "Unexpected or missing Lean source")
    graph = {}
    for p in files:
        code = read(p)
        require(not p.is_symlink() and code.startswith("module\n") and len(code.splitlines()) <= 10000,
                f"Module header, symlink or line limit: {p}")
        scan = re.sub(r"^#print axioms ", "", code, flags=re.M) if p == Path("Axioms.lean") else code
        if p == Path("Challenge.lean"):
            for statement in STATEMENTS:
                scan = scan.replace(statement, "", 1)
        match = BAN.search(scan)
        require(not match, f"Prohibited token in {p}: {match and match[0]}")
        if p not in nodes:
            continue
        deps = imports(code)
        require(all(n == "Mathlib" or n.startswith(("Mathlib.", "Nematic.")) for n in deps),
                f"Forbidden import in {p}")
        graph[p] = {Path(n.replace(".", "/") + ".lean") for n in deps if n.startswith("Nematic.")}
    visited = set()
    active = []

    def visit(p):
        if p in active:
            cycle = active[active.index(p):] + [p]
            raise SystemExit("Import cycle: " + " -> ".join(map(str, cycle)))
        require(p in graph, f"Missing module {p}")
        if p not in visited:
            active.append(p)
            for dep in sorted(graph[p]):
                visit(dep)
            active.pop()
            visited.add(p)

    visit(PUBLICATION)
    require(Path("Challenge.lean") not in visited, "Solution imports the statement")
    visit(Path("Challenge.lean"))
    require(visited == set(graph), f"Unreachable proof module: {set(graph) - visited}")
    return graph, inventory, files


SUPPORT = tuple(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff", "lean-toolchain", "lake-manifest.json", "lakefile.toml", "comparator.json",
    "LICENSE", "scripts/green.py", "scripts/margins.py", "scripts/measure.py", "scripts/index.py",
    "docs/Modules.md", "scripts/verify.sh", "scripts/check.py", "scripts/compare.sh",
    "formalization.yaml")))


def manifest(paths):
    """Hash the raw bytes of the verification inputs in path order."""
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n"
                   for p in sorted(paths, key=lambda p: p.as_posix()))


def fingerprint(files):
    return manifest([*files, *SUPPORT])


def digest(rows):
    return hashlib.sha256(rows.encode("utf-8")).hexdigest()


def check_manifest():
    """Check the recorded inputs offline without requiring any Lean build artifacts."""
    files = set(release_files())
    lean = {p for p in files if p.suffix == ".lean"}
    require(set(SUPPORT) <= files, "Unexpected or missing verification inputs")
    extra = files - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] in {"docs", "scripts"} for p in extra), "Unexpected files outside docs")
    rows = fingerprint(lean)
    require(rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
            "Verification inputs differ from the recorded manifest")
    print(f"Project: {len(files)} files, {sum(p.stat().st_size for p in files)} bytes")
    print(f"Lean files: {len(lean)}. Verification inputs: {len(rows.splitlines())}.")
    print(f"lean-sha256        {digest(manifest(lean))}")
    print(f"inputs-sha256      {digest(rows)}")


def run(logs, job):
    label, args = job
    dest = logs / (label + ".log")
    dest.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    with dest.open("xb") as output:
        p = subprocess.run(["lean", "-j1", "-s32768", "-DElab.async=false",
                            "-DautoImplicit=false", "-Dpp.unicode.fun=true", *args],
                           stdout=output, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    return label, p.returncode, dest, time.monotonic()-start


def report(result):
    label, status, path, _ = result
    output = read(path)
    print(output, end="", flush=True)
    if label == "Challenge.lean":
        lines = read(label).splitlines()
        expected = [f"{label}:{lines.index(s) + 1}:8: warning: declaration uses `sorry`"
                    for s in STATEMENTS]
        require(status == 0 and output.splitlines() == expected, "Unexpected statement diagnostics")
    else:
        require(status == 0 and "uses `sorry`" not in output, f"{label} failed (status {status})")
    return output


def batch(pool, logs, jobs):
    tasks = [pool.submit(run, logs, job) for job in jobs]
    return {job[0]: report(task.result()) for job, task in zip(jobs, tasks)}


def schedule(pool, logs, lib, graph):
    """Keep the longest chains moving. Check logs in a fixed topological order."""
    children = {p: [] for p in graph}
    remaining = {p: len(deps) for p, deps in graph.items()}
    for p, deps in graph.items():
        for d in deps:
            children[d].append(p)
    order = []
    pending = set(graph)
    while pending:
        ready = sorted(p for p in pending if not graph[p].intersection(pending))
        require(ready, "Cycle in project imports")
        order.extend(ready)
        pending.difference_update(ready)
    depth = {}
    for p in reversed(order):
        depth[p] = 1 + max((depth[c] for c in children[p]), default=0)
    print(f"Building {len(order)} modules, longest chain {max(depth.values())}.", flush=True)
    def key(p):
        # Start large sets of independent calculations early.
        return (-depth[p], -p.stat().st_size, p)

    queue = [key(p) for p in order if remaining[p] == 0]
    heapq.heapify(queue)
    running = {}
    results = {}
    index = 0
    while running or queue:
        while queue and len(running) < JOBS:
            p = heapq.heappop(queue)[-1]
            obj = (lib / p).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            job = (str(p), ["-o", str(obj), str(p)])
            running[pool.submit(run, logs, job)] = p
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(finished, key=running.get):
            p = running.pop(task)
            results[p] = task.result()
            if results[p][1] != 0:
                report(results[p])
            for c in children[p]:
                remaining[c] -= 1
                if remaining[c] == 0:
                    heapq.heappush(queue, key(c))
        while index < len(order) and order[index] in results:
            p = order[index]
            result = results.pop(p)
            report(result)
            index += 1
            print(f"[{index}/{len(order)}] Built {p} in {result[3]:.1f}s", flush=True)
    require(index == len(order), "Incomplete clean build")


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted(m[2].split(", ")) == sorted(AX), "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def build(work, graph, inventory):
    lib = work / "lib"
    lib.mkdir()
    logs = work / "logs"
    logs.mkdir()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    roots = [p for p in lean_path.split(os.pathsep)
             if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    for root in roots:
        for item in ("Nematic", "Solution.olean", "Challenge.olean"):
            require(not (Path(root) / item).exists(), f"Unexpected project artifacts in {root}")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *roots])
    print(f"One build pass, at most {JOBS} workers, one Lean thread each", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        schedule(pool, logs, lib, graph)
        reports = batch(pool, logs, [("axioms", ["Axioms.lean"])])
        check_axioms(reports["axioms"], inventory)
        print(f"Checked {len(inventory)} public theorems.", flush=True)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        ext = "dylib" if sys.platform == "darwin" else "so"
        lake = prefix / "lib" / "lean" / f"libLake_shared.{ext}"
        modules = work / "modules.txt"
        modules.write_text("".join(".".join(p.with_suffix("").parts) + "\n"
                                   for p in sorted(graph) if p != Path("Challenge.lean")), encoding="utf-8")
        driver = Path("scripts/Interface.lean")
        batch(pool, logs, [("interface", [f"--load-dynlib={lake}", "--run",
                                         str(driver), "comparator.json", str(modules)])])


def sysroot():
    return subprocess.check_output(["lean", "--print-prefix"], text=True).strip()


def prepare_exports(temp):
    """Check the exact result of this checkout's single build before invoking leanexport."""
    record = load_json(LAST)
    require(re.fullmatch("verify-[a-z0-9_]+", record["dir"]), "Invalid work path")
    work = ROOT / ".lake" / record["dir"]
    lib = work / "lib"
    require(not work.is_symlink() and not lib.is_symlink() and lib.is_dir(), "Missing build")
    require(record["prefix"] == sysroot(), "Toolchain changed")
    lean = {p for p in release_files() if p.suffix == ".lean"}
    rows = fingerprint(lean)
    require(digest(rows) == record["inputs"] and rows == read(work/"sources.sha256"),
            "Sources changed after verification")
    require(record["artifacts"] == digest(manifest(p for p in lib.rglob("*") if p.is_file())),
            "Project build changed after verification")
    path = record["lean_path"]
    require(path.split(os.pathsep)[0] == str(lib.resolve()), "Unexpected artifact root")
    cfg = load_json("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    # Lake 4.36.0, Lake/CLI/Check.lean, compareIt and primitiveTargets.
    builtin = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
    primitives = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
        Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
        List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
    targets = builtin + TARGETS + AX + primitives
    (temp / "targets").write_text(" ".join(targets) + "\n", encoding="utf-8")
    con_ron = os.environ.get("CON_RON_BIN", "/opt/palomar/bin/con-ron")
    cfg["external_kernels"] = {"con-ron": [con_ron, "--jobs=2", "--verified"]}
    with (temp / "config.json").open("x", encoding="utf-8") as f:
        json.dump(cfg, f, indent=2)
    print(path)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--prepare-exports":
        prepare_exports(Path(sys.argv[2]))
        raise SystemExit(0)
    if sys.argv[1:] == ["--manifest"]:
        check_manifest()
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest]")
    start = time.monotonic()
    graph, inventory, files = audit()
    print("Checking the module guide, integer Green coefficients and interpolation margins.", flush=True)
    tour = subprocess.check_output([sys.executable, "-B", "scripts/index.py"])
    require(tour == Path("docs/Modules.md").read_bytes(), "The module guide is out of date")
    regenerated = subprocess.check_output([sys.executable, "-B", "scripts/green.py"])
    require(regenerated == Path("Nematic/GreenNumbers.lean").read_bytes(),
            "Green coefficient table differs from the integer construction")
    subprocess.run([sys.executable, "-B", "scripts/margins.py"], check=True)
    inputs = fingerprint(files)
    print(f"Lean files: {len(files)}. Verification inputs: {len(inputs.splitlines())}.", flush=True)
    print(f"lean-sha256        {digest(manifest(files))}", flush=True)
    print(f"inputs-sha256      {digest(inputs)}", flush=True)
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=ROOT / ".lake"))
    print("Build directory:", work, flush=True)
    (work / "sources.sha256").write_text(inputs, encoding="utf-8")
    build(work, graph, inventory)
    require(fingerprint(files) == inputs, "Verification inputs changed during build")
    hashes = digest(manifest(p for p in (work / "lib").rglob("*") if p.is_file()))
    record = {"dir": work.name, "inputs": digest(inputs), "artifacts": hashes,
              "lean_path": os.environ["LEAN_PATH"], "prefix": sysroot()}
    (work / "record.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    (work / "record.json").replace(LAST)
    print(f"artifact-sha256    {hashes}", flush=True)
    print(f"All local Lean checks passed in {time.monotonic() - start:.1f} seconds.", flush=True)
