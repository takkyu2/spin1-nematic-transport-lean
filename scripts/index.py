#!/usr/bin/env python3
"""Print the dependency-ordered English guide to the Nematic modules."""

from collections import defaultdict
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1] / "Nematic"
CHAPTERS = [
    ("Microscopic model and thermodynamic limits", "Perron Bragg Density"),
    ("Lattice reflection positivity and infrared bounds", "Frame TensorBound Infrared Detection"),
    ("Uniaxial decomposition and spatial-average order laws", "OrderRotation PointGroup"),
    ("Local excitation compression and optical spin transport", "OpticalFormula Transport Component AxisPair"),
    ("Infinite-volume reflection and real-space dipole decay", "DirectionalDecay"),
    ("Time-zero random-loop moments and macroscopic-loop tails", "Observable SizeBias"),
    ("Certified lattice Green integrals and signed filters", "PacketZero MaskPrice"),
    ("Color-contraction diagrams and point-group orbits", "WireStar WireForce WireOrbit WireReflect WireRows"),
    ("Packed radix arithmetic and batch verification", "RadixTolerance BatchTile BatchReflect BatchTolerance"),
    ("Stationary commutators and residual budgets", "MaskLimit MaskLedger BeamWide BatchTriangle"),
    ("Width-4 variational strip trial states", "RightBandBound WeaveBound"),
    ("Coupling-dependent order bounds across the closed interval", "Span EndpointBBound EndpointCBound Quarter CrossingBound MainWindow Consequences"),
]


def info(p):
    data = p.read_bytes()
    head = data[:65536].decode("utf-8", errors="ignore")
    direct = re.findall(r"^(?:public )?import Nematic\.(\w+)", head, re.M)
    title = re.search(r"^# (.+)$", head, re.M)
    description = title[1].strip() if title else ""
    return direct, description, data.count(b"\n") + (not data.endswith(b"\n")), len(data)


def link(name):
    return f"[{name}](../Nematic/{name}.lean)"


def main():
    items = {p.stem: info(p) for p in sorted(ROOT.glob("*.lean"))}
    seen = set()
    order = []

    def visit(n):
        if n in seen:
            return
        seen.add(n)
        for dep in items[n][0]:
            visit(dep)
        order.append(n)

    parts = []
    for title, names in CHAPTERS:
        start = len(order)
        for name in names.split():
            visit(name)
        parts.append((title, order[start:]))
    if set(items) != seen:
        raise ValueError(sorted(set(items) - seen))

    print("# Module Index\n")
    print("[Overview](../README.md) · [Independent specification](../Challenge.lean) · "
          "[Proofs](../Solution.lean) · [Proof guide](Proof.md) · "
          "[Certificates](Certificates.md) · [Verification](Verification.md)\n")
    print("This dependency-ordered index lists all 1,044 modules under [`Nematic/`](../Nematic/) "
          "reachable from [`Solution.lean`](../Solution.lean). Each module appears after all of its "
          "direct `Nematic.*` imports; modules shared by several proofs appear in the earliest chapter "
          "that requires them. Parallel numerical certificate shards performing the same verification "
          "on different integer blocks are grouped together: `EndpointB*` shards certify the right "
          "endpoint ($J/K = -3/8$, $\\eta = 1/4$), and `EndpointC*` shards certify the left endpoint "
          "($J/K = -1/2$, $\\eta = 0$) while referencing the shared stationary commutator list in "
          "`EndpointBDrift`.\n")
    print("Counts are computed directly from raw bytes and physical lines by "
          "[`scripts/index.py`](../scripts/index.py) and exclude `Challenge.lean`, `Solution.lean`, "
          "`Axioms.lean`, and `scripts/Interface.lean`.\n")
    print("| Chapter | Files | Physical lines | Bytes |")
    print("| --- | ---: | ---: | ---: |")
    for title, names in [*parts, ("Total", order)]:
        rows = sum(items[n][2] for n in names)
        size = sum(items[n][3] for n in names)
        print(f"| {title} | {len(names):,} | {rows:,} | {size:,} |")

    for title, names in parts:
        print(f"\n## {title}\n")
        groups = defaultdict(list)
        for n in names:
            field = re.fullmatch(r"(Endpoint[BC](?:Run|Part|Pair|Check))\d+(x\d+)?", n)
            groups[field[1] if field else n].append(n)
        for group in groups.values():
            note = items[group[0]][1]
            if len(group) == 1:
                print(("* " + link(group[0]) + " — " + note).rstrip(" —"))
                continue
            print(f"* {note} ({len(group)} files)")
            for i in range(0, len(group), 6):
                print("  *", " · ".join(map(link, group[i:i+6])))


if __name__ == "__main__":
    main()
