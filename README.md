# Paths and perfect subtrees of binary trees

These Lean 4 proofs compare four tasks for binary trees: finding a path, finding a sequence of distinct paths, finding a perfect subtree, and finding a perfect subtree that still satisfies the size condition on the input.

For the [finite cut condition](#finite-cuts), **all four principles are equivalent to weak König’s lemma in every Turing ideal**. For positive measure, the separation of the sequence principle from the perfect subtree principle is [conditional on preservation](#preservation-and-separation).

## Main results

A Turing ideal $`J`$ (`IsIdeal`) is a nonempty collection of binary sequences closed under Turing reducibility and finite joins. We use the standard natural numbers. In a principle interpreted in $`J`$, both the input tree and the requested output must have codes in $`J`$ (`Domain.fromCodes`). Weak König’s lemma in $`J`$ (`Domain.WKL`) says that every infinite binary tree coded in $`J`$ has a path in $`J`$.

Statements about individual trees, their full path sets, and countable covers use ordinary Cantor space unless an ideal is specified. A principle requires the indicated output for **every** eligible input. Lean names below omit the common namespace.

| Principle | Required output | Lean definition |
| --- | --- | --- |
| One path | A path through the tree | `Domain.One` |
| Sequence | A single real coding pairwise distinct paths | `Domain.Minus` |
| Perfect subtree | A nonempty subtree in which every node has two incompatible extensions | `Domain.Plain` |
| Perfect subtree with a size bound | A perfect subtree satisfying the same size condition | `Domain.Plus` |

| Result | Lean theorem |
| --- | --- |
| For the [finite cut condition](#finite-cuts), each of the four principles is equivalent to weak König’s lemma in $`J`$. | `Domain.ideal_classification` |
| **Classically**, a perfect subtree can retain the exponent and at least half the cut bound. Requiring a subtree coded in $`J`$ for every such input in $`J`$ is equivalent to weak König’s lemma in $`J`$. | `Flow.positive_perfect`, `Domain.ideal_preserve_bound_iff` |
| Each of the last three principles for finite cuts implies all three corresponding principles for positive measure in $`J`$. | `Domain.ideal_comparison` |
| For positive measure, the perfect subtree principle implies the sequence principle in $`J`$. | `PPlain.minus` |
| A computable tree can contain at least three quarters of every level and have no computable path. | `Diagonal.witness` |
| **Conditional:** preservation for the fixed tree `unpack Small.code` yields a countable Turing ideal satisfying the sequence principle for positive measure but not the perfect subtree principle for positive measure. | `Packet.separation_witness`, `Packet.separation` |

## Notation and principles

A binary tree $`T\subseteq 2^{<\mathbb N}`$ is closed under initial segments. Its path set $`[T]`$ consists of the infinite binary sequences whose initial segments all belong to $`T`$. Write $`[\sigma]`$ for the cylinder of sequences extending the finite word $`\sigma`$. A tree code gives the characteristic function of membership on codes of words. A sequence code $`G`$ gives the bits of its paths by $`G_i(r)=G(\langle i,r\rangle)`$, using `Nat.pair`.

### Finite cuts

A cut at height $`N`$ is a finite prefix-free set $`C`$ of nodes of $`T`$ of length at most $`N`$ such that every node at height $`N`$ extends some member of $`C`$. For a rational exponent $`0<s\le 1`$ and $`k\in\mathbb N`$, the bound $`B_{s,k}(T)`$ requires that at **every** height and for **every** such cut,

$$
\sum_{\sigma\in C} 2^{-\lceil s\,\mathrm{length}(\sigma)\rceil} \ \ge\ 2^{-k}.
$$

The condition `DimPos` is the existence of $`s,k`$ satisfying this bound. The classification concerns this particular formulation of positive Hausdorff dimension. It does not establish an equivalence with the definition using arbitrary metric covers.

- **Covers.** For fixed $`s,k`$, the bound is equivalent to requiring that in every countable cylinder cover of **all** of $`[T]`$, some finite partial sum of the same weights reaches $`2^{-k}`$. Covering just the paths in $`J`$ is not enough (`Content.bound_iff_partial`).
- **From weak König’s lemma.** A flow assigns nonnegative mass to each node so that a node’s mass is the sum of its children’s masses. A path through the tree of finite approximations codes such a flow, with the mass of each node bounded by its cut weight. The nodes of positive mass form a perfect subtree satisfying $`B_{s,k+1}`$. The encoding and decoding maps preserve membership in a Turing ideal (`Domain.WKL.preserve_bound`, `Domain.flowMaps_of_ideal`).
- **To weak König’s lemma.** Number positions from zero. A word belongs to the padded tree if its bits at positions $`4i+1`$, read in order, form a word of the input tree and all its bits at positions $`4i+3`$ are zero. The other bits are free. For an infinite input, the padded tree satisfies $`B_{1/2,0}`$ but has measure zero. Reading positions $`4i+1`$ of any path recovers an input path (`Padding.pad_bound`, `Padding.not_positive`, `Padding.reversal`).

The distinction between classical and coded existence matters even at exponent one. The tree in `Diagonal.witness` satisfies $`B_{1,1}`$ but has no computable perfect subtree (`bound_one_iff`, `Diagonal.no_computable_perfect`). In the ideal of computable reals its set of available paths is empty, although the full path set has positive measure.

### Positive measure

A tree has positive measure if at least a fraction $`2^{-k}`$ of the words at every level belong to it, for some fixed $`k`$. This is equivalent to $`B_{1,k}(T)`$ for some $`k`$ (`positive_iff_bound`). For positive inputs, $`\mathsf{P}^-`$ (`PMinus`) requests a coded sequence of distinct paths, $`\mathsf{P}`$ (`PPlain`) a perfect subtree, and $`\mathsf{P}^+`$ (`PPlus`) a positive perfect subtree. In every Turing ideal,

$$
\mathsf{P}^{+} \ \Longrightarrow\ \mathsf{P} \ \Longrightarrow\ \mathsf{P}^{-}
\ \Longrightarrow\ \text{one path through each positive tree}.
$$

The first implication forgets positivity of the output (`PPlus.forget`). For the second, search for a splitting extension in the perfect subtree, start a path from one successor, and continue the search from the other. The membership code suffices to compute the whole sequence (`Search.pathTable_computes`, `PPlain.minus`). The last implication reads row zero (`PMinus.one`, using `Domain.Minus.one` and `Domain.extraction_of_ideal`).

## Further results

### Simultaneous choices of cylinders

At precision $`i`$, call a word $`\sigma`$ accurate for a positive tree $`T`$ if for every $`m`$, including zero, at least a fraction $`1-2^{-(i+3)}`$ of its extensions by $`m`$ bits belong to $`T`$. For each individual precision, such a word exists (`Density.individual`).

Fix a family $`F`$ of available codes for trees, binary predicates, decision functions, word sequences and sequences of finite lists. Under the five closure assumptions below, the following three principles are equivalent (`Density.Family.simultaneous`):

1. For every available positive tree, there is **one available sequence of words** whose $`i`$th word is accurate at precision $`i`$ for all $`i`$.
2. For every available positive tree, there is **one available sequence of finite lists** $`C`$ such that for every $`i`$, some word in $`C(i)`$ is accurate at precision $`i`$. The sequence must work for all precisions at once.
3. For every available binary predicate $`H`$ on pairs of natural numbers, there is one available decision function $`D`$ satisfying $`D(e)=1\iff\exists t\, H(e,t)=1`$ for all $`e`$.

The equivalence persists when the first two principles are restricted to trees containing at least three quarters of every level and containing every word whose even positions are all one.

The closure assumptions (`Density.Family.Maps`) require the following transformations to preserve availability:

- Form the predicate recording a failure of the density inequality at a finite level.
- Select a word at each precision from a decision table when the searches terminate.
- Replace each word in a sequence by its singleton list.
- Construct the binary tree encoding a given predicate $`H`$.
- From $`H`$ and a sequence of lists $`C`$, form the decision table obtained by searching for witnesses below the maximum word length in $`C(e+1)`$.

The last search is correct when the lists solve the task for the tree encoding $`H`$. It does not need to identify the accurate word.

### Sequences of paths

- **Countably many trees.** Given a positive tree $`W`$ and a sequence of positive trees $`T_i`$, there exists one sequence of distinct paths through $`W`$ that computes such a sequence for each $`T_i`$. For each index, a fixed finite prefix is prepended to every row. No uniform choice of prefixes is asserted (`Translations.master`, `Translations.exists_arrays`, `Translations.computes_translate`).
- **A unique accumulation point.** Suppose $`X_i`$ agrees with $`Y`$ on the first $`\ell_i`$ bits but disagrees before position $`\ell_{i+1}`$, where the lengths strictly increase. The sequence computes its tree of prefixes. Its paths are exactly the $`X_i`$ and $`Y`$, and $`Y`$ is their only accumulation point. For $`\ell_i=(i+1)(i+b)`$, the level sizes have a primitive recursive lower bound tending to infinity (`Comb.tree_computes`, `Comb.path_set`, `Comb.unique_accumulation`, `Comb.effectively_proper`).

### Accumulation points and finite deletions

Write $`K^{(d)}`$ for the result of taking the set of accumulation points $`d`$ times, starting with $`K^{(0)}=K\subseteq 2^{\mathbb N}`$. Consider the family of clopen sets meeting $`K`$. A clopen set here is a finite union of cylinders.

Fix $`t\ge 2`$ colors, a rational threshold $`0<\eta<1`$, a length $`n`$ and a clopen set $`H`$ to exclude. Give each length-$`n`$ word an independent uniform color. For each coloring of infinite sequences whose color classes are clopen, take the set of points outside $`H`$ whose color agrees with the color of their length-$`n`$ prefix. At depth zero, the test requires the probability that this set is **not** in the family to be less than $`\eta`$ for every such coloring.

At depth $`d+1`$, for every fixed $`m`$ and all sufficiently large $`L`$, the depth-$`d`$ test must still hold after adding any union of at most $`m`$ length-$`L`$ cylinders to $`H`$.

For the family of clopen sets meeting $`K`$, allowing arbitrary colorings gives the same test. The theorem `Packet.hits_test` identifies the clopen-coloring version with `Hit.W` at each depth. The corresponding eventual test `Hit.R` is equivalent to infinitude of $`K^{(d)}`$ (`Packet.hits_pass`).

- The depth-$`d`$ test holds exactly when $`(1-1/t)^r<\eta`$, where $`r`$ counts the length-$`n`$ cylinders meeting $`K^{(d)}\setminus H`$ (`Hit.test_count`).
- With $`H=\varnothing`$, the test holds for every $`t,\eta`$ and all sufficiently large $`n`$ depending on them exactly when $`K^{(d+1)}\ne\varnothing`$ (`Hit.r_iff`).

## Preservation and separation

The same tests make sense for any family of clopen sets. A family is upward closed if it contains every clopen superset of each of its members. For a tree $`S`$ and a finite collection of binary oracles $`O`$, the invariant `Packet.invariant` at depth $`d`$ rules out an upward closed family that is computably enumerable relative to $`O`$, has every member meeting $`[S]`$, and passes the eventual test at depth $`d`$.

- **Initialization.** Let $`S`$ be the tree `unpack Small.code`, constructed by diagonalizing against computable lists of words. This is a separate construction from `Diagonal.witness`. The code is computable. The tree is prefix closed, has no computable path and contains at least three quarters of each level (`Small.code_computes`, `Small.code_closed`, `Small.code_positive`, `Small.code_bound`, `Small.no_computable_path`). The invariant holds at depth zero with no oracles (`Packet.initial`).
- **Consequence.** Under the invariant, the closure of any sequence of paths through $`S`$ computable from $`O`$ has finite $`d`$th derivative. The same holds for the path set of a pruned tree enumerable relative to $`O`$ whose paths all lie in $`[S]`$. Pruned means that every node extends to a path through the tree (`Packet.array_rank`, `Packet.rank_ce`).

**Preservation hypothesis** (`Packet.Extension`). For this fixed $`S`$, whenever the invariant holds at depth $`d`$ for $`O`$, every positive binary tree $`T`$ admits a sequence of distinct paths such that adjoining its code to $`O`$ preserves the invariant at depth $`d+1`$. The input $`T`$ need not be computable from $`O`$.

**This hypothesis is not proved in Lean here.** Both `Packet.separation` and `Packet.separation_witness` take it as an explicit argument. The resulting ideal contains the code of $`S`$ but no code for a perfect subtree of $`S`$.

The sufficient hypothesis `Packet.Nonforcing` requires a forcing order with a starting condition such that every completion gives paths with the agreement and departure pattern described [above](#sequences-of-paths) (`Packet.Answers`), and no refinement forces a program to enumerate a family violating the next invariant. This is equivalent to preservation with that extra pattern (`Packet.nonforcing_iff_scheduled`), which implies ordinary preservation (`Packet.extension_of_nonforcing`). Neither assertion is assumed as a Lean axiom.

## Build and verify

Install Git and [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
lake build
lake env lean -DwarningAsError=true Verify.lean
```

The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. The cache command downloads precompiled Mathlib dependencies. The build treats warnings as errors. [Verify.lean](Verify.lean) checks that each source module is publicly imported and included in the audit with its private declarations. It prints selected theorem types and checks transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. This check does not discharge hypotheses in theorem statements.

## Background

- George Barmpalias and Wei Wang study the measure principles $`\mathsf{P}^-`$, $`\mathsf{P}`$ and $`\mathsf{P}^+`$ in [*Pathwise-randomness and models of second-order arithmetic*](https://doi.org/10.1016/j.ic.2024.105181), *Information and Computation* 299 (2024), 105181.
- In [the Tianyuan 2025 problem collection, §5](https://arxiv.org/html/2507.03972v1#S5), Wei Wang asks whether $`\mathsf{RCA}_0`$ proves $`\mathsf{P}^-\to\mathsf{P}`$ (Problem 10) and asks for a dimension analogue (Problem 11). The latter does not specify a notion of dimension. The finite cut results above concern one interpretation in Turing ideals, not derivability over $`\mathsf{RCA}_0`$.
