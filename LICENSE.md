# Licenses and attribution

Copyright © 2026 LVfa for the original contributions. The author name for citation is **LVfa**.

The Lean proof code, transcribed data and original attributions are covered in [the Lean supplement’s license table](lean/LICENSE.md).

| Files | Terms |
| --- | --- |
| `paper/*.tex`, both preprint PDFs, the READMEs, `FOUNDATION.md` and original descriptive material | The text by LVfa is licensed under Creative Commons Attribution 4.0 International. [Legal code](licenses/CC-BY-4.0.txt) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| `scripts/*.py` | The original checker, source-audit and typesetting code by LVfa is licensed under the MIT License. [MIT](licenses/MIT.txt) |
| `data/rectangles.json.gz`, LVfa's assembly in `data/claim.json`, and `results/verification.json` | LVfa's certificate selection and arrangement are licensed under CC BY 4.0. The numerical comparisons identify the public certificates credited below. |
| `data/bpz_seed.json`, `data/rules.json` | Apache License 2.0. Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. LVfa transcribed the arrays and rules directly from the pinned Apache-licensed Lean sources, added explicit transversal lists and reordered the terminal word list. Each file includes a modification notice. [Apache-2.0](licenses/APACHE-2.0.txt) · [BPZ source and license](https://github.com/spectra-research/shannon-capacity-lean/tree/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65) |
| `data/exchanges.txt`, `data/inan_700.json`, `data/side_codes.json.gz` | CC BY 4.0. Emirhan Inan, *Certificates for new lower bounds on the Shannon capacity of C7 and C13* (2026). The exchange file is unchanged. LVfa assembled the comparison JSON from Inan's published integer and his slot strings, and adapted his seven label lists by replacing selected positions in six lists. [Original notice](licenses/Inan-NOTICE.txt) · [Deposited work](https://doi.org/10.5281/zenodo.24517880) · [Pinned sources and license](https://github.com/emirhaninan/shannon-capacity-c7/tree/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb) |

The 367-word main code is due to Polak and Schrijver. The 272-exchange file includes Tandon's eight earlier exchanges. The precise source files, digests and transformations are given in [FOUNDATION.md](FOUNDATION.md).

The technical comparison uses the public 360-digit integer and the mathematical fact that the same five-dimensional set occupies overlapping positions in *Coordinated Edits of Rectangle Codes for the Shannon Capacity of the Seven-Cycle*. The optional source checker reads its pinned witness at runtime. The release includes its citation and the compared number. [Public witness](https://github.com/k4its1t/c7-shannon-capacity-certificates/blob/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits/witness.json)
