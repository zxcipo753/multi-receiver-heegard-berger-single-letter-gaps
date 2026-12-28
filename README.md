# Multi-receiver suboptimality in the Heegard–Berger problem

**Qian Peng and Peiwei Wu** · [Paper and Lean archive, v1.0.2](https://doi.org/10.5281/zenodo.25709682) · [All versions](https://doi.org/10.5281/zenodo.25695034)

Sole corresponding author · Qian Peng <qianpeng@student.unimelb.edu.au>

Can a description shared across several independent pairs of receivers erase
the advantage of coding across time? For the ordered lists in equation (1),
the answer is no. The single-letter costs add across pairs even if layers
reach overlapping sets of receivers in any order. A block code can save a
number of bits per sample that grows linearly with the receiver count, even
when each receiver observes just one bit.

## What the rates mean

The [finite model](HB/Regions.lean) takes independent copies of the **joint**
law of a source and its side observations. The encoder sees only the source
word. Each receiver sees the same fixed-length message and its own side word.
Losses are nonnegative. Function Hamming loss is one for an incorrect value
of a prescribed function of the source and zero otherwise. Logarithms are
base two and rates are bits per source sample.

* **R⋆** is the infimum rate in the closed upward hull of deterministic block
  codes of positive length. Losses are expectations averaged over positions.
  Zero budget allows vanishing average loss.
* **L** allows any finite ordered list of jointly generated symbols. Every
  layer targets a nonempty receiver set. Sets may repeat. Charge each layer
  the largest conditional entropy among its targets given that receiver's side
  and earlier received layers. Subtract the joint entropy of **all** layers
  conditional on the source once.
* **C** uses one common symbol $W$ and a private symbol $P_i$ for each
  receiver. Its cost is $\max_i I(X;W\mid Y_i)+\sum_i I(X;P_i\mid W,Y_i)$.

For L and C take the closed convex upward hull of the cost and actual loss
vectors. A finite latent variable is drawn given only the source. It can
encode the entire tuple of auxiliaries, with arbitrary correlations. Each
decoding function must agree on latent inputs with the same received symbols.
It may also use that receiver's side observation. “Unrestricted” concerns the
choices within equation (1). The charge and decoding rule stay fixed.
All rates use extended-real infima, with +∞ for an empty slice. Numerical gaps
refer to feasible budgets. Sizes count designated alphabets.

## What changes relative to earlier results

For researchers in multiterminal rate-distortion theory, the question is
whether an achievable one-letter description remains optimal when receivers
can share refinements. [Heegard and Berger (1985)](https://doi.org/10.1109/TIT.1985.1057103)
give the two-decoder common and private construction. For two receivers
L = C. The authors' [earlier paper, Theorem 1](https://doi.org/10.5281/zenodo.25695735)
gave a gap above $1991/24576$ at $2^{-15}$ and unbounded gaps at zero
distortion as the alphabets grow. Here the direct sum controls lists that
interleave many such problems. The new bounds also address binary sides
and fixed positive distortions.

[Timo, Chan and Grant (2011)](https://doi.org/10.1109/TIT.2011.2158472)
exhibited three decoders for which the uncorrected subset sum in equation (2)
is zero despite a positive operational rate. The present gaps go in the
opposite direction. The achievable rate L can **exceed** R⋆. Neither the
uncorrected formula nor their revised bound is a comparison target.
The [Wyner–Ziv (1976)](https://doi.org/10.1109/TIT.1976.1055508) single-auxiliary
expression supplies the meaning of the singleton term below.

## Five numbered results

Names are relative to `HB`. Write $k$ for the receiver count,
$a=\lfloor k/2\rfloor$ and $c=k-2a$. A scalar budget applies to every receiver.

### 1. Finite gaps

For every $k\ge 2$, [`Family.theorem_one`](HB/TheoremOne.lean) gives two
function Hamming instances with $|X|=2^{31a+c}$ and $|Y_i|\le 512$.
At $D=2^{-12}$ both satisfy

$$R_\star\le a(15+2^{-10})+c,\qquad C-R_\star\ge L-R_\star>23a/100.$$

For deterministic observations these bounds hold on the whole cube
$0\le D_i\le 2^{-12}$, with $L-R_\star\ge a\log_2(6/5)$ at its origin.
Independent uniform side replacements with probability $2^{-192}$ give
the second instance full joint support. Its guarantee is at the displayed
positive budget. The 512 limit applies per side alphabet. A target set
can include all $k$ receivers. For odd $k$, Lean adds an independent fair
source bit and a receiver with a singleton side and constant demand. The
paper's proof instead asks that receiver for the extra bit and sends it.

### 2. Binary observations

For $k\ge16$, put $m=\lfloor k/16\rfloor$.
[`Family.theorem_two`](HB/TheoremTwo.lean) gives deterministic binary
observations and Boolean demands with $|X|=2^{30m}$ and
$L-R_\star>m/100$ at $D=2^{-16}$. Each copy uses two sets of eight bit
positions. Spare receivers copy one observation and demand constant
`false`. The paper duplicates a bit receiver. The Lean result requires
neither full support nor both values to occur at each position.

[`constant_sides`](HB/Achievability.lean) gives equality of all three rates
at every budget for general finite losses when each side alphabet has at
most one letter. Hence two is the minimum **maximum side alphabet size**
for a strict gap in this range. Whether fewer than 16 receivers suffice
with binary sides remains open here.

### 3. Distortion and growth

[`Family.theorem_three`](HB/TheoremThree.lean) treats fixed nonnegative
function Hamming budgets. If at most one entry is below one, `few_active`
gives $C=L=R_\star$ for every instance. If two distinct entries are below
one, [`Family.unbounded`](HB/Divergence.lean) gives, for **each** real
threshold $M$, a finite instance on that receiver set with the original
budgets, finite operational rate and $L-R_\star>M$. The instance and side
cap may depend on $M$. Each fixed feasible finite instance has a finite gap.

For each fixed $0\le D<1$, [`Family.polynomial_family`](HB/Growth.lean)
gives an integer exponent $b$ such that for every $k\ge2$ there is an
instance with $|Y_i|\le k^b$ and $L-R_\star>a(\log_2 k+1)$. This implies
the paper's weak inequality. The proof uses $b=32u+1$ with a natural
$u$ satisfying $u(1-D)>9$. The exported statement asks for existence of
$b$. It does not claim the explicit side estimate from Section 10.

[`Family.orders`, `Family.envelope` and `Family.polynomial_upper`](HB/TheoremThree.lean)
give matching growth orders. For the lower bounds the cap or exponent can
depend on $D$ and is fixed before $k$. The upper bounds follow from
[`side_ceiling`](HB/Ceiling.lean), which bounds $C-R_\star$ by
$\sum_i\log_2 |Y_i|$ for arbitrary nonnegative losses in the finite model.

| Individual side cap | Attainable lower bound on $L-R_\star$ for every $k\ge2$ | Upper bound on $C-R_\star$ |
| --- | --- | --- |
| Constant $B$ | $>k/3$ for some fixed $B$ | $k\log_2 B$ |
| Polynomial $k^b$ | $>k\log_2(k)/3$ for some fixed $b$ | $bk\log_2 k$ |

### 4. Achievability

[`proposition_four`](HB/Achievability.lean) gives operational achievability
of every list generator and $R_\star\le L\le C$ at every budget for a
nonempty receiver set. `list_achievable` includes the whole closed list
region, even for an empty receiver set.
[`common_inclusion` and `list_le_common`](HB/Conversion.lean) embed every
common-plus-private cost and loss vector into the list generators and
pass the comparison to their boundaries. The embedding resamples private
symbols conditionally while preserving each receiver's relevant marginal.

### 5. Direct sum

[`Groups.theorem_five`](HB/TheoremFive.lean) partitions receivers by a
bijection from the disjoint union of groups of size one or two. The global
source and tuple of independent coordinates determine each other on the
whole sample space. The proof uses a finite order of groups and a common
finite coordinate type, which can contain disjoint copies of different
alphabets. [Losses factor pointwise and each marginal side channel factors
in law](HB/Marginal.lean) through the local coordinate. Side observations
need not be jointly independent.

At the restricted local budgets, R⋆ adds and L equals the sum of local C
for pairs and the one-auxiliary rate for singletons. `singleton` equates C
with that last expression when the receiver is unique.
[`small_group`](HB/SmallGroups.lean) gives L = C for any nonempty receiver
type of size at most two. [`pair_identity`](HB/Conversion.lean) gives the
two-receiver case indexed by `Bool`.

`Groups.independent_entropy` derives entropy additivity from recovery and
the product law. With the same partition, locality and recovery, the two
general sums assume this entropy equality directly.
[`Groups.operational_sum`](HB/OperationalSum.lean) permits arbitrary finite
group sizes. [`Groups.list_direct_sum`](HB/Direct.lean) sums local **list**
rates for arbitrary nonempty finite groups. It imposes no two-member cap.

## How the finite witnesses work

A matching across positions lets each receiver copy an answer from its own
side word. For a single sample, two prediction tables produce a zero-one
matrix. Its largest bilinear value over real unit vectors, maximized over
tables, controls the posterior entropy bound.

* [`Grid.exact_relation`](HB/Relation.lean) gives $2^{30}$ records over
  256 symbols for each choice of flag. In both orientations **every**
  subrelation has norm at most $128/(6/5)$ for the tagged construction
  or $128/(40/39)$ for the swap-invariant construction.
  `Grid.binary_relation` turns any relation satisfying the second
  `Grid.Good` predicate into an involution with an injective record
  description and the second norm bound. The proof uses random colorings
  and integer tests. These non-strict thresholds suffice for strict rate
  gaps. `Grid.rhoBound` defines them, and the library lemma `Grid.rhoBound_eq`
  identifies them with the proof parameters. Neither is a separate target.
* [`Converse.tagged_bounds`](HB/Gaps.lean) assumes $2^{30}$ records,
  256 question symbols, injectivity of the questions and answers and the
  tagged norm bound in both orientations. For a uniform record and fair
  tag it gives R⋆ at most 15 on the deterministic cube, the origin and
  cube gaps of result 1 for one pair, and the noisy bounds at $2^{-12}$.
  [`Grid.pair_witness`](HB/Witness.lean) concludes that a pair with
  $2^{31}$ source letters and 512 side letters attains these bounds and
  has full support after noise. Its proof supplies the table hypotheses.
* [`Split.merge_rate`](HB/Merge.lean) groups digit receivers into word
  receivers. At each sum of digit budgets the resulting L is at most
  the digit-list rate. [`Grid.binary_witness`](HB/Witness.lean) gives a
  uniform $2^{30}$-letter source and an involution serving 16 bit receivers
  with $R_\star\le15+2^{-10}$ and gap above $1/100$ at $2^{-16}$.
  The involution and rate ceiling are explicit in this witness. The
  general binary theorem states the gap without requiring either property.

The comparison excludes the stronger mutual-information ceiling in
equation (15), unnumbered examples, optimization of the sufficient moment
test and standalone numerical checks. It does not classify all single-letter
formulas. Novelty and priority have not been established.

## Checking the interface

[HBMultiChallenge.lean](HBMultiChallenge.lean) states all [38 targets](comparator.json)
independently of the proof imports. The five numbered coverage lists in the
release's `verification.json` account for 28 of them. The other ten are model
lemmas. Each selected theorem has one intentional Challenge placeholder.
`hamming_family_nonneg` is a proved helper. [HBMultiSolution.lean](HBMultiSolution.lean)
publicly imports the [local proof library](HB.lean) in a separate environment.

| Supporting lemmas in `HB` | What they check |
| --- | --- |
| `hamming_nonneg` | A correct function value costs zero and a mistake costs one, so the loss is nonnegative. |
| `Law.iid_total`, `Law.extend_total`, `Law.vector_total` | Independent repetitions, a conditional draw and products of finite coordinate laws each have total mass one. Empty products are allowed. |
| `Law.mass_nn`, `Law.mass_total` | Each observable value has nonnegative mass. Summing over a finite codomain gives one. |
| `Layers.targets` | The live-layer condition gives a nonempty set of receivers for every layer. |
| `uniform_total` | Uniform weights on a nonempty finite alphabet sum to one. |
| `replMass_nn`, `replMass_total` | Optional replacement masses are nonnegative on any finite alphabet. They sum to one if the alphabet is nonempty. |

The project pins Lean 4.35.0 and Mathlib. On a verification host the strict
proof build is `lake --wfail build`. Build the statement file separately with
`lake build HBMultiChallenge`. The comparison permits only `propext`,
`Quot.sound` and `Classical.choice`.

### Pre-submission evidence

The reported Colab revision is `14c57ad399f2a6bc6de0d372a229f1dc977512a9`.
Both supplied logs list all 38 targets for both modules. They omit the Git
hash, warn of a Mathlib URL change and explicitly disable the sandbox.

* Comparator returned zero with Lean default, `con-ron --verified` and
  `con-leche --verified`. Each of the latter two accepted 23,509 declarations.
  `leanchecker-paranoid` also returned zero.
* A standalone `lean4lean` attempt encountered an incompatible file header.
  A separate Comparator run records acceptance by Lean paranoid and by
  `lean4lean` after checking 23,506 declarations. The partial log ends when
  NanoDa starts. The advisory `nanoda_bin` run reportedly hit a memory
  limit above 50 GiB. No NanoDa acceptance is claimed for this comparison.

The archived checks concern the original 134 roots and their dependencies.
The archive's manuscript hash predates the formalization paragraph and
updated author disclosure. The five numbered statements match its recorded
digest. These checks establish neither protected Palomar verification nor
registration.

## Provenance and license

The authors report reviewing the paper and formalization scope. They credit
Antigravity and Codex with proof exploration, Lean work, verification scripts
and drafting. Parts of the [earlier proof library](https://doi.org/10.5281/zenodo.25695735)
were adapted. This repository names model proof obligations, makes numeral
casts explicit and adds the comparison interface. Codex performed the static
statement and source review. [formalization.yaml](formalization.yaml) records
source relationships and limitations.

This repository uses the [MIT License](LICENSE). Zenodo lists the
[cited deposit](https://doi.org/10.5281/zenodo.25709682) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
