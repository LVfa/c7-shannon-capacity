# Physical inputs and attribution

Run the finite checker from the supplement root.

```sh
python3 -I -B scripts/foundation.py
```

The default input directory is `data/` at the supplement root. An optional positional argument selects another data directory. The mathematics runs offline using the Python standard library. The separate command below compares the distributed data to six SHA-256-pinned upstream files. It uses read-only HTTPS requests.

```sh
python3 -I -B scripts/verify_sources.py
```

## Physical base and the two automorphisms

A word with coordinates \(x_0,\ldots,x_4\) has integer encoding \(\sum_{i=0}^{4}7^i x_i\). The checker reconstructs the five-dimensional seed from physical points. It measures distance by the maximum of the five circular coordinate distances. For the main code the counts at distances 2 and 3 are 12,522 and 54,639. For the auxiliary code the corresponding counts are 12,520 and 54,641. Each accounts for all 67,161 unordered pairs of its respective set.

The eight private neighbours each see exactly their designated centre in the closed neighbourhood of the main code. The two complementary transversals are independent, and no auxiliary point sees both. The seven cardinalities in order \(B,N,A,D,O,H,V\) are \((359,322,19,26,8,8,8)\). Here \(D\) sees the horizontal transversal and \(A\) sees the vertical transversal. This is the Gao gadget with profile \((367,8,367,322,26,19)\). Its five-dimensional main code is due to Polak and Schrijver. The eight pairs appear in the construction of Itty, Rosin, Carstensen and Reichman. Gao developed the product construction and Buys, Polak and Zuiddam supplied the strengthened base and seven-family framework. [Polak and Schrijver](https://doi.org/10.1016/j.ipl.2018.11.006) · [Itty et al.](https://arxiv.org/abs/2607.21517) · [Buys, Polak and Zuiddam](https://arxiv.org/abs/2607.29681) · [Tandon, Definitions 1–2 and Lemma 1](https://arxiv.org/html/2608.30273v1#S2.SS4.SSS1)

For the ten-dimensional side code the map on each five-coordinate block is
\[
T(x_0,x_1,x_2,x_3,x_4)=(2-x_1,x_3,x_0,2-x_2,x_4)\pmod{7}.
\]
The main code of the ordinary product consists of the rectangles indexed by \(BB,HD,VA,DV,AH,ON,NO\). Their 21 pairwise separation obligations hold. Applying \(T\) in both blocks preserves them. Inan's exchange list removes 272 points of the resulting code and inserts 272 fresh points. The checker compares the corresponding five-coordinate fibres and both physical closed balls for each insertion against all kept points and earlier insertions. The code has 134,753 points, of which 27,512 avoid the neutral neighbourhood. Inan credits Tandon's original eight exchanges and describes twelve additional 15-for-15 exchanges and 84 additional one-for-one exchanges. [Tandon, Appendix B.1](https://arxiv.org/html/2608.30273v1#A2.SS1) · [Inan's method and credits](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/README.md)

Each higher-arity side code uses the same isometry in each five-coordinate block,
\[
s^*(x_0,x_1,x_2,x_3,x_4)=(x_0,2-x_2,x_4,x_1,2-x_3)\pmod{7}.
\]
The extra physical label, also present in the [coordinated-edits witness](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits), is \(Z=(N\setminus\{4092,15643\})\cup\{6494,15685\}\). Its 322 points form an independent set. Among the original seven labels, the complete physical separation test gives exactly \(Z\perp A,D,H\). Consequently the checker recomputes the available separating coordinate for every pair of listed label words. For a fixed word, the intersection of the index bitsets for conflicting labels in each coordinate must contain just its own index. Within a label rectangle, product independence follows from independence of its physical factors.

## Side counts

For the two parity classes of a five-dimensional auxiliary word, the even class is \(N\) and the odd class is \(A\cup D\). The ordinary product assigns even parity to equal bits, so induction gives the even-parity class in every ordinary product of these blocks. Reversing the horizontal and vertical transversals preserves both classes. For \(s^*(x)\), record the subset of the two classes whose closed neighbourhood contains the point. The counts for \(N\) in mask order (empty, even only, odd only, both) are \((0,206,0,116)\). The counts for \(Z\) are \((0,206,2,114)\).

For a given letter let \(S,U,V,D'\) denote, respectively, its size, its number of nonempty masks, its number of singleton masks, and its even-only count minus its odd-only count. In a product rectangle the avoiding count is
\[
q=\prod_i S_i-\prod_i U_i+
       \tfrac12\left(\prod_i V_i-\prod_i D'_i\right).
\]
The first difference counts tuples containing an empty mask. Among the other tuples, precisely the all-singleton tuples with odd total parity avoid even parity. The signed-product identity counts these. The checker sums the formula over the mutually separated rectangles, with \(j=\sum\prod_i S_i\).

| Five-coordinate blocks | Label words | \(N\to Z\) positions | \(j\) | \(q\) for Inan's labels | \(q\) used here |
|---:|---:|---:|---:|---:|---:|
| 2 | exchanged physical code | 0 | 134753 | 27512 | 27512 |
| 3 | 21 | 5 | 49496015 | 12843063 | 12845591 |
| 4 | 59 | 6 | 18185380033 | 5419212384 | 5419732352 |
| 5 | 166 | 23 | 6682859200815 | 2169812061039 | 2169998393375 |
| 6 | 493 | 67 | 2456189457170401 | 842020795989552 | 842098072687136 |
| 7 | 1383 | 186 | 902811969467537039 | 320055843697850823 | 320078883384751271 |
| 8 | 4104 | 0 | 331856002501885176641 | 119951089236350818536 | 119951089236350818536 |
| 9 | 14189 | 1935 | 121990569825869329058799 | 44481329160610169034951 | 44483816296595156742055 |

Of the 20,415 label words of lengths 3 through 9, 1,181 contain at least one \(Z\). Their 2,222 occurrences project to \(N\) in Inan's code. This recovers every word of every source array in its original order. Using those projected words and the three pinned published slot expressions, `foundation.py` reconstructs Inan's 360-digit integer and compares it with `data/inan_700.json`. The dimension is \(4(40+80+55)=700\). The 700th root truncated downward at 30 places is \(3.258840587664197635098417303468\). [Inan's certificate](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/certificate.txt) · [Zenodo archive](https://doi.org/10.5281/zenodo.24517880)

## Data provenance and redistribution

- **`data/bpz_seed.json`, `data/rules.json` — Apache-2.0.** Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. LVfa prepared the JSON transcriptions directly from the Apache-licensed Lean files at commit `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`. The two point lists are sorted. The array of coloured pairs is rendered as integer pairs and two complementary endpoint lists, with the Lean Boolean true selecting the horizontal endpoint. The substitutions are transcribed as letter strings. The order of the words in the terminal set is permuted to match the certificate's indexing. The scientific attribution for the original 367-word code is Sven Polak and Alexander Schrijver. [Five-dimensional data](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/BaseC7Data.lean) · [Substitutions](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/Substitutions.lean) · [Terminal code](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/TerminalCodes.lean) · [Licence](https://www.apache.org/licenses/LICENSE-2.0)
- **`data/exchanges.txt` — CC BY 4.0.** Emirhan Inan, *Certificates for new lower bounds on the Shannon capacity of C7 and C13* (2026), commit `a710d89afaf32cf1dd85c3b0c7cff556f1f49afb`. The file is a byte-for-byte copy. SHA-256 is `6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131`. [Exchange file](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/exchanges.txt) · [Upstream notice](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/NOTICE) · [Licence](https://creativecommons.org/licenses/by/4.0/)
- **`data/side_codes.json.gz` — CC BY 4.0.** Adapted by LVfa from Emirhan Inan's seven label-code arrays in the same release. The source JSON SHA-256 is `0b74f3fda95c1ee02032fb0d792a63798d1c1089bd2da54ee36659d8fe05e399`. The adaptation extracts the arrays, changes selected \(N\) positions to \(Z\) in six arrays, and serializes all seven together as gzip-compressed JSON. Inan's length-eight array is used verbatim as a sequence of words. [Source construction](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/construction.json) · [Licence](https://creativecommons.org/licenses/by/4.0/)
- **`data/inan_700.json` — CC BY 4.0.** LVfa combined Inan's published dimension and exact integer with his three slot strings to support the independent numerical reconstruction. The six upstream file digests are recorded in `verify_sources.py`. The licences and Inan's third-party notice accompany this release. [Published integer](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/certificate.txt) · [Published slot strings](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/construction.json) · [Licence](https://creativecommons.org/licenses/by/4.0/)
- **`foundation.py`, `verify_sources.py` — MIT.** Copyright (c) 2026 LVfa. These exact-arithmetic and provenance checks were written for this certificate. This text is © 2026 LVfa and licensed under CC BY 4.0. [Licence for the text](https://creativecommons.org/licenses/by/4.0/)
