# Lean certificate for a 700-coordinate code in the seven-cycle

This supplement proves the 2026-11-28 LVfa code from public revision `49bbfc1cb79f2ab570b1b6644fefd1facd610851`. The theorem `C7.publishedCode700 : C7.CodeAt 700 C7.M` has no premises. It supplies exactly as many indexed physical words as the published 360-digit integer. Distinct indices have a coordinate at cyclic distance at least two. In `Certificate.lean`, `C7.sevenCycleSupremum` expresses the resulting strict 30-place lower bound using mathlib's `SimpleGraph.cycleGraph 7`, the independence numbers of its positive strong powers, and their real supremum. [中文说明及证据链](README.md) · [Original release](https://github.com/LVfa/c7-shannon-capacity/tree/49bbfc1cb79f2ab570b1b6644fefd1facd610851)

## Replay

Run these commands from `lean/` after `cd lean` at the repository root. The finite proof and exact integer comparisons run offline with Python 3.10+ and the Lean 4.32.2 standard distribution.

```sh
(cd .. && sha256sum -c SHA256SUMS)
python3 -I -B tools/check_sources.py
python3 -I -B replay.py --core --build-dir ../../c7-core-build
```

The full theorem about the real supremum also uses mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`. From `lean/`, the following commands place mathlib next to this repository and fetch its official cache for the imports used. If a checkout at this revision and its cache are already available, point `--mathlib` at that directory.

```sh
git clone --depth 1 --branch v4.32.2 https://github.com/leanprover-community/mathlib4.git ../../mathlib-c7
(cd ../../mathlib-c7 && lake exe cache get Mathlib/Analysis/SpecialFunctions/Pow/Real.lean Mathlib/Combinatorics/SimpleGraph/Clique.lean Mathlib/Combinatorics/SimpleGraph/CycleGraph.lean)
python3 -I -B replay.py --mathlib ../../mathlib-c7 --build-dir ../../c7-lean-build
```

The output directory must be empty. The 103-module full run reconstructs all local proof objects. The comparison proof uses both complete integers and strict bounds for each root, including the 18-place Coordinated Edits interval. Finite checks use kernel reduction. Real and graph results use only the standard axioms recorded in the audit. Python's transcription, hashing and external file identity are outside the kernel, and the finite proof does not accept their results as axioms. See the [exact source replays](evidence/source-replay.txt), [complete build transcript](evidence/lean-full.log), [key theorem signatures](src/FinalAudit.lean), and [licenses](LICENSE.md).
