# Verification record

| | |
|---|---|
| Lean | 4.35.0, arm64 macOS |
| Mathlib | `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; dependencies as pinned in `lake-manifest.json` |
| Command | `lake build`, after deleting the project's build directory |
| Result | `Build completed successfully (9050 jobs)`, exit code 0, 2026-12-10 |

`Challenge`, `Solution` and `Verify` were compiled from source in that run. Mathlib and its
dependencies were taken from prebuilt object files at the pinned revisions.

- `build.log`: full output. The warnings are `declaration uses sorry` for the five statements of
  `Challenge.lean` and one style-linter message in `Solution.lean`.
- `axioms.txt`: the `depends on axioms` lines of `build.log`, printed by `Verify.lean`. All fifteen
  theorems depend on `propext`, `Classical.choice`, `Quot.sound` only.

The words `sorry`, `axiom`, `native_decide`, `admit` do not occur in `Solution.lean`; in `Verify.lean` only the `#print axioms` commands match.
The namespace `AbcInequalityRationals` in `Challenge.lean` and `Solution.lean` is the text of the
source file (sha256 in `NOTICE`) minus its `import Mathlib` line and its last declaration.
Comparator was not run locally; the Palomar preflight workflow runs it.
