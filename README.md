# A 700-coordinate lower bound for the Shannon capacity of the seven-cycle

**LVfa · 28 November 2026** · [English preprint](paper/c7-capacity-en.pdf) · [中文预印本](paper/c7-capacity-zh.pdf) · [中文说明](README.zh-CN.md) · [Lean verification](lean/README.en.md)

An explicit independent set of size $M$ in the 700th strong power of $C_7$ gives

$$
\Theta(C_7)\geq M^{1/700}>3.258840740007218172580904627979.
$$

The construction uses 22,001 nonempty rectangles on ten aligned coordinate blocks. The exact 360-digit integer and both length-700 comparison integers are in [claim.json](data/claim.json). The 30-place decimal is rounded down. No 368-word code in length five is claimed. The Lovász upper bound is approximately 3.3176672074, and the exact capacity remains open.

## Lean 4 verification

Lean 4.32.2 proves `C7.publishedCode700 : C7.CodeAt 700 C7.M` from the published coordinates and rectangles. Two distinct indices have a separating physical coordinate. The full theorem `C7.sevenCycleSupremum` gives the lower bound above for mathlib’s seven-cycle. The proof also checks the 30-place truncation of the construction’s rate and the strict comparison to the Coordinated Edits integer. [Replay instructions](lean/README.en.md) · [Theorem statements](lean/THEOREMS.md) · [Axiom audit](lean/evidence/theorem-audit.txt)

From the repository root, the finite proof runs offline with Python 3.10+ and the pinned Lean toolchain.

```sh
cd lean
python3 -I -B tools/check_sources.py
python3 -I -B replay.py --core --build-dir ../../c7-core-build
```

## Replay the Python checks

From this directory, run the following with Python 3.10 or later. The numerical proof uses the standard library and works offline.

```sh
sha256sum -c SHA256SUMS
python3 -I -B scripts/verify.py
python3 -I -B scripts/crosscheck.py
```

The two verifiers share the physical base and side-code checker. It starts with coordinates, checks the 272 exchanges, reconstructs all eight side sizes and neighborhood counts, and recomputes Inan's published integer from his original codebooks. The two outer proofs use separate implementations of the recursive geometry, cardinality and pair coverage.

| Output | Grouped verification | Expanded verification |
| --- | ---: | ---: |
| Rectangles | 22,001 | 22,001 |
| Unordered pairs certified | 242,011,000 | 242,011,000 |
| How pairs are counted | 241,631,680 by prefix, 379,320 by tail | 239,887,123 by identical realization, 1,839,622 by shared frame, 284,255 by recursive fibres |

Both programs check the strict integer inequalities for the decimal bracket, and both compare the three cardinalities at length 700. The second implementation obtains the decimal independently by integer bisection. Expected machine-readable results are in [verification.json](results/verification.json). BPZ’s earlier Lean project verifies its published building blocks. This repository also formalizes the full 700-coordinate construction. [Lean proof](lean/src/Certificate.lean)

## Construction and public comparisons

The 367-word five-dimensional seed is due to Polak and Schrijver. Itty, Rosin, Carstensen and Reichman constructed a ten-dimensional code. Gao developed the product gadgets. Buys, Polak and Zuiddam supplied the enhanced base, the ternary rule S3b and the terminal code K4a. Tandon’s heterogeneous product permits different independent side codes on different right fibres. Inan supplied the input side-code lists and the 272-exchange ten-dimensional side code. LVfa's supplement specifies the physical tree choices at the expanded terminal rectangles and verifies their compatibility. Detailed input attribution, transformations, counts and license boundaries appear in the accompanying notes. [Preprint references](paper/references.tex) · [Physical inputs](FOUNDATION.md) · [Licensing](LICENSE.md)

| Certificate at length 700 | Downward truncation of the 700th root |
| --- | ---: |
| Emirhan Inan | 3.258840587664197635 |
| *Coordinated Edits of Rectangle Codes* (repository account k4its1t) | 3.258840600867091819 |
| LVfa | **3.258840740007218172** |

The first comparison is to the original 360-digit integer. The ZIP in Zenodo v1 has SHA-256 `66f3c3921d61f9bfd20be6aaa43a5ef3dda9feb4e23d2a746a2b00b621906b09`. Its `c7/certificate.txt` and the pinned GitHub certificate both hash to `95b640a2ba662764cddd1d9bf2b589cae3d4d9b157234748426dd6d2859ed7b1`. The program verifies that digest using the original two-field line and reconstructs the cardinality independently. [Zenodo](https://doi.org/10.5281/zenodo.24517880) · [Original integer](https://raw.githubusercontent.com/emirhaninan/shannon-capacity-c7/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/certificate.txt) · [PR 398](https://github.com/teorth/optimizationproblems/pull/398)

The second comparison uses the 26 November public manuscript and the integer in its witness. We replayed its finite verifier and geometric replay. Its witness SHA-256 is `593531e9ad7cd7ff14c60cb1672e1df1df6e12518ebec95d6b8219d02647dcf8`. The two constructions use the same 322-point factor $Z$ at 1,791 common positions in Inan's ordered lists. Our certificate uses it at 2,222 positions and the other witness at 1,870. The approximate root gains over these two published integers are $1.52343\times10^{-7}$ and $1.39140\times10^{-7}$, respectively. The comparisons cover these identified sources as checked on 28 November 2026. [Coordinated-edits preprint and programs](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits) · [Witness](https://github.com/k4its1t/c7-shannon-capacity-certificates/blob/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits/witness.json)

The public optimization table listed Tang's earlier 680-dimensional value, $3.258838705444608\ldots$, with an asterisk at the revision checked. We use the two original certificates above for the numerical comparisons. The manuscript makes no priority claim. [Table at the checked revision](https://github.com/teorth/optimizationproblems/blob/b87c0523a2dafd5544a15f436a101b9962715da4/constants/9a.md) · [Tang's original certificate](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate/tree/b5d6c2c2c981f89f5c62f3db9d26dab045464f81)

To verify provenance as well, the following commands read the pinned public sources over HTTPS.

```sh
python3 -I -B scripts/verify_sources.py
python3 -I -B scripts/check_edits_source.py
```

## Certificate format

All indices in [rectangles.json.gz](data/rectangles.json.gz) are zero-based. Its 264 gadget instructions refer only to earlier instructions. The four opcodes are `b` (base), `f` (flip), `p` (ordinary product) and `h` (heterogeneous product). The last takes a left node, a right node, an auxiliary source node and two side choices `own` or `flat`. An `own` choice uses the left gadget's auxiliary code. A `flat` choice uses the checked codebook at the left input's block length.

The 49 representations are lists of one gadget index or three ordered indices combined by S3b. Each of the 87 tokens is a representation index and a family label. Each tail triple is a list of three token indices. Each of the 11 templates is a list of tail-triple indices. A parent record contains seven prefix token indices followed by a template index. Concatenating a prefix with each of its template's triples determines actual rectangles of block lengths $(40,80,55,40,80,55,175,40,80,55)$. This representation fixes all 2,401 parents and 22,001 children without any search or external results file.

## Typeset the papers

Install XeLaTeX with `fontspec`, `amsmath`, `unicode-math`, `geometry`, `booktabs`, `tabularx`, `xcolor` and `hyperref`, plus Latin Modern (including Latin Modern Math) and Noto Serif CJK SC fonts. The script compiles both papers twice and writes the PDFs to `paper/`. Use `--output DIRECTORY` to choose another destination. The mathematical replay does not require TeX.

```sh
python3 -I -B scripts/build_papers.py
```

The [English](paper/c7-capacity-en.tex) and [Chinese](paper/c7-capacity-zh.tex) sources share [typesetting and exact data](paper/common.tex) and [references](paper/references.tex). The paper and original documentation are CC BY 4.0. LVfa's Python code is MIT. The data and external materials have the terms specified in [LICENSE.md](LICENSE.md).
