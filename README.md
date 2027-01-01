# Multi-Receiver Suboptimality of Unrestricted Single-Letter Descriptions in the Heegard–Berger Problem: Linear-in-k, Binary-Side-Information, and Ω(k log k) Gaps

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 28, 2026 · [Published record](https://doi.org/10.5281/zenodo.25695034) · [Preprint](main.pdf) · [LaTeX source](main.tex) · [Repository](https://github.com/zxcipo753/multi-receiver-heegard-berger-single-letter-gaps)

The companion paper [A counterexample to single-letter optimality in the two-decoder Heegard–Berger problem](https://doi.org/10.5281/zenodo.25695735) treats two decoders. This paper asks whether sharing descriptions across arbitrary subsets of receivers can eliminate the gap.

## Results

Let $R_*$ be the operational rate, $L$ the ordered-subset rate of equation (1), and $C$ the common-plus-private rate. Both constructions are achievable, so $R_*\le L\le C$. The list defining $L$ may have any finite length, repeated targets, correlated auxiliaries and arbitrary finite alphabets. The rate charge and decoding rule are fixed by Section 2. The direct-sum theorem in Section 7 gives $L=C$ for two receivers and adds the local costs for independent groups of one or two.

| Setting | Lower bound on $L-R_*$ in bits per sample |
| --- | --- |
| $k\ge2$, side alphabets of size at most 512, $D=2^{-12}$ | Strictly above $0.23\lfloor k/2\rfloor$, including a full-support instance |
| $k\ge16$, binary observations and demands, $D=2^{-16}$ | Strictly above $\lfloor k/16\rfloor/100$ |
| Fixed $0\le D<1$, polynomial side alphabet sizes | At least $\lfloor k/2\rfloor(\log_2 k+1)$ |

The examples use Hamming loss on functions of the source. With arbitrary finite alphabets, the gap is unbounded across instances exactly when two or more budgets are below one. The uncorrected subset expression in equation (2) vanishes on the feasible domain for $k\ge3$ and is a separate comparison.

The two alphabet minima in Section 6 apply only to the moment test in equation (10). Section 11 proves the minimum maximum side size is two for $k\ge16$. Other global minima remain open. The countable test of Section 3 gives no finite decision procedure for general equality.

## Reproduction

Run in the package directory with Python 3.9 or newer and assertions enabled. The verifier uses only the standard library. Check the supplied files before rebuilding the PDF because a local TeX build can change its bytes.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -IB -W error verify.py
tectonic main.tex
```

A successful run ends with `All exact checks passed.` The script checks the finite moment comparisons, size exclusions, error and rate margins, and binary splitting constants. It also tests 224 binary linear examples and exhausts 4,096 tagged and 256 untagged toy blocks. The large relations and permutation lists are specified by existence proofs and deterministic selection. The script neither builds them nor proves the general entropy inequalities.

The checksum list covers the manuscript, PDF, verifier, README, citation file and Lean 4 companion archive. It omits itself and the hidden Zenodo metadata so the same command works on the public files alone.

## Lean 4 Companion Archive

The companion archive `heegard-berger-all-k-lean4-v102.tar.gz` formalizes Theorems 1–3, Proposition 4 and Theorem 5 in the finite-alphabet model of Sections 1 and 2. Inside the archive, `SCOPE.md` maps each numbered result to its Lean declarations and documents where the formal constructions differ from the manuscript (including the polynomial growth exponent for Theorem 3 at $k\ge 2$). Unnumbered examples, optimization of the sufficient moment test and the standalone numerical checks in `verify.py` are outside its scope. The manuscript gives $O_D((1+\log k)k^{4/(1-D)})$ side symbols per receiver. The formal proof gives the cap $k^{32q+1}$ for a fixed integer $q$ with $q(1-D)>9$. Both imply the polynomial envelope in Theorem 3. The archive includes `SHA256SUMS`, `verification.json`, replay scripts and verification logs.

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
