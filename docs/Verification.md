# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Finite certificates](Certificates.md) · [Module index](Modules.md) ·
[Build log](verification/verify.log) · [Comparator log](verification/compare.log) ·
[Usage profile](verification/usage.tsv) · [Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean Linux verification executed on 2026-12-26 UTC
(`17:19:04` to `20:08:35` UTC) on an x86\_64 Linux VM (`Lean 4.36.0`,
commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib `v4.36.0`,
commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), followed by packaging into
this standalone repository. All 1,048 `.lean` source files
(`Lean SHA256: 6e208035bb27bf938a1a2d8adeb706e06b93933ef4b2c0fd9adb81de7319d368`)
are byte-for-byte identical to the VM-verified build. Standalone English
packaging updated [`formalization.yaml`](../formalization.yaml),
[`CITATION.cff`](../CITATION.cff), [`scripts/index.py`](../scripts/index.py),
[`docs/Modules.md`](Modules.md), [`scripts/check.py`](../scripts/check.py),
[`scripts/verify.sh`](../scripts/verify.sh),
[`scripts/compare.sh`](../scripts/compare.sh), and
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
updating `Inputs SHA256` from the VM-recorded
`5e1e46dff32888ce5b8e2bb217bd1e6ad1a7a2bf8f2a3c0ff8baf6a0607891ea` to
`81c5a886619d672eddc3642e74fa1a00f71408a0795408768968ecbf7f30c361` while
preserving `Lean SHA256` unchanged, as confirmed offline by
`python3 -B scripts/check.py --manifest` and by the `PalomarSubmission`
(`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`) static and live ORCID audit.

## Observed timings and resource usage

| Stage | Elapsed time | Observed peak PSS | Exit status |
| --- | ---: | ---: | ---: |
| [`scripts/verify.sh`](verification/verify.log) (4 workers, single-threaded Lean each) | 1,771.1 s | 15.45 GiB | 0 |
| [`scripts/compare.sh`](verification/compare.log) (fresh exports + `con-ron` + Lean kernel) | 8,400.38 s | 8.85 GiB | 0 |
| Combined verification | 10,171.48 s (~169 min 31 s) | 15.45 GiB | 0 |

The combined wall time of approximately 169 min 31 s fits with roughly 180 min
of margin inside the 350 min Palomar runner budget, and the observed peak PSS
of 15.45 GiB remains well below the 31.4 GiB RAM of the default Palomar
submission runner (`palomar-namespace-16x32-v1`).

Fresh `leanexport` outputs from the verified build measured 122,012,639 bytes
for `Challenge` and 1,111,221,158 bytes for `Solution` (ephemeral artifacts
excluded from the repository). During `scripts/compare.sh`:

* `con-ron --jobs=2 --verified` accepted all **83,413 exported declarations**
  (observed from `+413.76 s` to `+2,647.45 s`, elapsed **2,233.69 s** or
  ~37 min 14 s, well within the 60 min initial `con-ron` window; process HWM
  8,370,220 KiB).
* Lean's default kernel (`leanchecker`) subsequently replayed and accepted the
  same export (observed from `+2,649.41 s` to `+8,398.62 s`, ~95 min 49 s;
  process HWM 6,011,696 KiB), ending with `Your solution is okay!` and exit
  status 0.

## Build breakdown by certificate family

The clean single-pass build compiled all 1,046 project modules (`Challenge.lean`,
`Solution.lean`, and 1,044 `Nematic/` modules; longest import chain 99 modules).
Summing per-module build times from [`verify.log`](verification/verify.log)
(overlapping across the 4 parallel workers):

| Module group | Files | Sum of module build times |
| --- | ---: | ---: |
| Right-endpoint Gram products (`EndpointBPair*`) | 325 | 2,492.2 s |
| Left-endpoint Gram products (`EndpointCPair*`) | 153 | 1,012.8 s |
| Width-4 variational strip states (`Weave*`, `Crossing*`, `RightBand*`) | 36 | 1,347.0 s |
| Residual tolerance bins (`EndpointBCheck*`, `EndpointCCheck*`) | 72 | 836.7 s |
| Shared commutator lists (`EndpointBRun*`, `EndpointCRun*`) | 26 | 316.4 s |
| Endpoint orbit blocks and summaries (`EndpointBPart*`, `EndpointCPart*`, etc.) | 60 | 218.9 s |
| Remaining analytical and core modules | 374 | 719.0 s |
| Total | 1,046 | 6,943.0 s |

The slowest single module was
[`Nematic/RightBandBody.lean`](../Nematic/RightBandBody.lean) at 105.2 s.
Zero compilation errors occurred. Aside from the 18 intentional `sorry`
warnings at the theorem slots of [`Challenge.lean`](../Challenge.lean), six
non-fatal linter notices (unused tactic/variable notices in `Diagonal.lean`,
`Reset.lean`, and `Harmonic.lean`) are preserved transparently in
[`verify.log`](verification/verify.log).

## Scope of local audits

1. **Static source, metadata, and generator checks.**
   [`scripts/check.py`](../scripts/check.py) verifies toolchain and Mathlib
   commits, canonical Apache-2.0 `LICENSE` text, `formalization.yaml` and
   `CITATION.cff` consistency, exact `comparator.json` targets, repository size
   and per-file limits, `module` headers, prohibited tokens (`sorry`, `axiom`,
   `native_decide`, `unsafe`, `partial`, `implemented_by`, etc.) outside the 18
   placeholders in `Challenge.lean`, import acyclicity and full reachability of
   all 1,045 solution modules, byte-exact regeneration of
   [`docs/Modules.md`](Modules.md) (`scripts/index.py`) and
   [`Nematic/GreenNumbers.lean`](../Nematic/GreenNumbers.lean)
   (`scripts/green.py`), and independent exact-rational Bernstein margin checks
   ([`scripts/margins.py`](../scripts/margins.py)).
2. **Axiom and full local declaration audit.**
   [`Axioms.lean`](../Axioms.lean) confirms that every one of the 18 targets
   depends exclusively on `[propext, Classical.choice, Quot.sound]`.
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input and audits all **22,709 local kernel declarations** in `Solution`
   (including 12,761 theorems, 9,605 definitions, and 51 compiler-generated
   `._unsafe_rec` implementations verified unreachable from any logical
   declaration) and all **283 non-placeholder declarations** in `Challenge`
   (47 theorems, 219 definitions, 2 recursive implementations), confirming
   exact model-definition and theorem-type agreement via `Lake.Check.compareAt`
   and `Lake.Check.checkAxioms`.
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) confirms that committed
   [`comparator.json`](../comparator.json) carries no `external_kernels` key,
   creates a temporary configuration enabling `con-ron --jobs=2 --verified`,
   exports fresh `.ndjson` environments from the verified private build, and
   runs `lake comparator` so both `con-ron` and Lean's default kernel
   independently accept all 18 targets.

## Repository metrics and cryptographic fingerprints

| Item | Checked value | Palomar limit |
| --- | --- | --- |
| Standalone checkout size | 1,074 files, 351,488,694 bytes (335.21 MiB) | 524,288,000 bytes (500 MiB) |
| Lean source files | 1,048 `module` files, longest 1,019 lines (`GreenNumbers.lean`) | 10,000 lines per file |
| `Challenge.lean` | 668 lines, 29,787 bytes | 1,000 lines, 102,400 bytes |
| Comparison targets (`comparator.json`) | 18 theorems, 3 standard axioms | |
| Solution proof modules | 1,045 (`Solution.lean` + 1,044 `Nematic/*.lean`) | |
| Audited local kernel declarations | 22,709 (`Solution`) + 283 (`Challenge` model) | |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` | Verbatim Apache-2.0 |
| `Lean SHA256` (1,048 Lean files) | `6e208035bb27bf938a1a2d8adeb706e06b93933ef4b2c0fd9adb81de7319d368` | Unchanged from VM build |
| `Inputs SHA256` (1,064 inputs) | `81c5a886619d672eddc3642e74fa1a00f71408a0795408768968ecbf7f30c361` | Recorded in `sources.sha256` |

## Measurement methodology and caveats

Resource samples in [`usage.tsv`](verification/usage.tsv) were collected on
Linux by [`scripts/measure.py`](../scripts/measure.py), polling per-process
RSS/HWM roughly every 2 s and proportional set size (PSS) roughly every 10 s
across the process tree (clocks reset independently at the start of `verify.sh`
and `compare.sh`; public logs replace the absolute workspace path with
`<project>`). Sampled PSS maxima are empirical observations rather than strict
cgroup upper bounds.

These records document a local self-assessment on an x86\_64 Linux VM and do
not guarantee identical runtime or memory usage on Palomar's hosted runners,
registry acceptance, or independent peer review.

## Reproducing from a fresh checkout

```sh
python3 -B scripts/check.py --manifest
```

Full build and dual-kernel check on Linux:

```sh
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=4 ./scripts/verify.sh
./scripts/compare.sh
```
