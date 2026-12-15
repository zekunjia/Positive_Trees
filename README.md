# Paths and perfect subtrees of binary trees

These Lean 4 proofs compare four existence principles for binary trees: finding one path, finding a sequence of distinct paths, finding a perfect subtree, and finding a perfect subtree satisfying a given size condition.

For trees satisfying a positive lower bound on the costs of finite cuts, **all four principles are equivalent to weak König’s lemma in every Turing ideal**. For positive measure, the construction of an ideal separating sequences of paths from perfect subtrees is conditional on a [preservation hypothesis](#preservation-and-separation).

## Main results

A Turing ideal $`J`$ is a nonempty collection of binary sequences closed under Turing reducibility and finite joins. We use the standard natural numbers. Both the input tree and the requested output must have codes in $`J`$. Weak König’s lemma in $`J`$ means that every infinite binary tree coded in $`J`$ has a path in $`J`$.

For a given size condition, each principle applies to every binary tree satisfying it. The names in the right column are Lean declarations, with the common namespace omitted.

| Principle | Required output | Lean definition |
| --- | --- | --- |
| One path | A path through the tree | `Domain.One` |
| Sequence | A single real coding pairwise distinct paths | `Domain.Minus` |
| Perfect subtree | A nonempty subtree in which every node has two incompatible extensions | `Domain.Plain` |
| Perfect subtree with a size bound | A perfect subtree satisfying the same size condition | `Domain.Plus` |

| Result | Lean theorem |
| --- | --- |
| For the [finite cut condition](#finite-cuts), each of the four principles is equivalent to weak König’s lemma in $`J`$. | `Domain.ideal_classification` |
| With the exponent fixed, a perfect subtree can retain at least half the given lower bound on cut costs. | `Flow.positive_perfect` |
| Each of the last three principles for finite cuts implies all three corresponding principles for positive measure in $`J`$. | `Domain.ideal_comparison` |
| For positive measure, the perfect subtree principle implies the sequence principle in $`J`$. | `PPlain.minus` |
| There is a computable tree containing at least three quarters of each level but having no computable path. | `Diagonal.witness` |
| **Conditional:** if the preservation hypothesis holds, some countable Turing ideal satisfies the sequence principle for positive measure but fails the perfect subtree principle for positive measure. | `Packet.separation` |

## Notation and principles

A binary tree $`T\subseteq 2^{<\mathbb N}`$ is closed under initial segments. Its path set $`[T]`$ consists of the infinite binary sequences whose initial segments all belong to $`T`$. Write $`[\sigma]`$ for the cylinder of sequences extending the finite word $`\sigma`$. A tree code gives the characteristic function of membership on codes of words. A sequence code $`G`$ gives the bits of its paths by $`G_i(r)=G(\langle i,r\rangle)`$, using `Nat.pair`.

### Finite cuts

A cut at height $`N`$ is a finite prefix-free set $`C`$ of nodes of $`T`$ of length at most $`N`$ such that every node at height $`N`$ extends some member of $`C`$. For a rational exponent $`0<s\le 1`$ and $`k\in\mathbb N`$, the bound $`B_{s,k}(T)`$ requires that at **every** height and for **every** such cut,

$$
\sum_{\sigma\in C} 2^{-\lceil s\,\mathrm{length}(\sigma)\rceil} \ \ge\ 2^{-k}.
$$

The condition `DimPos` is the existence of $`s,k`$ satisfying this bound. The classification concerns this particular formulation of positive Hausdorff dimension. It does not establish an equivalence with the definition using arbitrary metric covers.

- **Covers.** For fixed $`s,k`$, the bound is equivalent to the following statement: in every countable cover of $`[T]`$ by cylinders, some finite partial sum of the same weights reaches $`2^{-k}`$ (`Content.bound_iff_partial`).
- **From weak König’s lemma.** A path through a binary tree of finite approximations codes a flow. The nodes carrying positive flow form a perfect subtree satisfying $`B_{s,k+1}`$ (`Domain.WKL.preserve_bound`).
- **To weak König’s lemma.** Encode each bit of an infinite tree in a block of four positions: a free bit, the input bit, a free bit, and zero. The resulting tree satisfies $`B_{1/2,0}`$ but has measure zero. Reading the second bit of each block recovers a path through the input tree (`Padding.pad_bound`, `Padding.not_positive`, `Padding.reversal`).

### Positive measure

A tree has positive measure if there is a $`k`$ such that at least a fraction $`2^{-k}`$ of the words at every level belong to the tree. This is equivalent to $`B_{1,k}(T)`$ for some $`k`$ (`positive_iff_bound`). The three principles `PMinus`, `PPlain` and `PPlus` require, respectively, a coded sequence of distinct paths, a perfect subtree and a positive perfect subtree. In every Turing ideal,

$$
\mathsf{P}^{+} \ \Longrightarrow\ \mathsf{P} \ \Longrightarrow\ \mathsf{P}^{-}
\ \Longrightarrow\ \text{one path through each positive tree}.
$$

The middle implication uses only the membership code of the perfect subtree. Search for a splitting extension, take one successor to start a path, and continue the search from the other successor. This computes one code for the entire sequence (`Search.pathTable_computes`).

## Further results

### Simultaneous choices of cylinders

For a positive tree and a precision $`i`$, choose a word $`\sigma`$ such that for every $`m`$, at least a fraction $`1-2^{-(i+3)}`$ of the words obtained by appending $`m`$ bits to $`\sigma`$ are in the tree. For one precision, such a word always exists (`Density.individual`).

For families of codes closed under the five transformations in `Density.Family.Maps`, the following tasks are equivalent (`Density.Family.simultaneous`):

1. Choose such a word for each $`i`$ in a single sequence.
2. Give a finite list for each $`i`$ containing at least one correct choice.
3. Given a binary predicate $`H`$ on pairs of natural numbers, form the characteristic function of $`\{e:\exists t\, H(e,t)=1\}`$.

The equivalence persists if the first two tasks are restricted to trees containing at least three quarters of every level and containing the fixed perfect subtree whose bits at even positions are all one.

### Sequences of paths

- **Countably many trees.** Given a positive tree $`W`$ and a sequence of positive trees $`T_i`$, there is a sequence of distinct paths through $`W`$ that computes such a sequence for each $`T_i`$. Each reduction uses a fixed finite prefix; the prefixes need not be uniformly computable (`Translations.master`).
- **A unique accumulation point.** Suppose $`X_i`$ agrees with $`Y`$ on the first $`\ell_i`$ bits but disagrees before position $`\ell_{i+1}`$, where the lengths strictly increase. The sequence computes its tree of prefixes. Its paths are exactly the $`X_i`$ and $`Y`$, and $`Y`$ is their only accumulation point. For $`\ell_i=(i+1)(i+b)`$, the level sizes have a primitive recursive lower bound tending to infinity (`Comb.tree_computes`, `Comb.path_set`, `Comb.unique_accumulation`, `Comb.effectively_proper`).

### Accumulation points and finite deletions

Write $`K^{(d)}`$ for the result of taking the set of accumulation points $`d`$ times, starting with $`K^{(0)}=K\subseteq 2^{\mathbb N}`$. Consider the family of clopen sets meeting $`K`$. A clopen set here is a finite union of cylinders.

Fix $`t\ge 2`$ colors, a rational threshold $`0<\eta<1`$, a length $`n`$ and a clopen set $`H`$ to exclude. Give each length-$`n`$ word an independent uniform color. For each coloring of infinite sequences whose color classes are clopen, take the set of points outside $`H`$ whose color agrees with the color of their length-$`n`$ prefix. At depth zero, the test requires the probability that this set is **not** in the family to be less than $`\eta`$ for every such coloring.

At depth $`d+1`$, for every fixed $`m`$ and all sufficiently large $`L`$, the depth-$`d`$ test must still hold after adding any union of at most $`m`$ length-$`L`$ cylinders to $`H`$.

- The depth-$`d`$ test holds exactly when $`(1-1/t)^r<\eta`$, where $`r`$ counts the length-$`n`$ cylinders meeting $`K^{(d)}\setminus H`$ (`Hit.test_count`).
- With $`H=\varnothing`$, the test holds for every $`t,\eta`$ and all sufficiently large $`n`$ depending on them exactly when $`K^{(d+1)}\ne\varnothing`$ (`Hit.r_iff`).

## Preservation and separation

For a tree $`S`$ and finite collection of binary oracles $`O`$, the invariant at depth $`d`$ rules out any family of clopen sets that is upward closed, computably enumerable relative to $`O`$, consists of sets meeting $`[S]`$, and passes the preceding eventual test at depth $`d`$. The family need not be the family of all clopen sets meeting a fixed set.

- For an explicit computable positive tree $`S`$, the invariant holds at depth zero with no oracles (`Packet.initial`).
- Under the invariant, the closure of any sequence of paths through $`S`$ computable from $`O`$ has finite $`d`$th derivative. The same holds for the path set of any pruned tree enumerable relative to $`O`$ whose paths all lie in $`[S]`$ (`Packet.array_rank`, `Packet.rank_ce`).

**Preservation hypothesis** (`Packet.Extension`). Whenever the invariant holds at depth $`d`$, every positive binary tree admits a sequence of distinct paths such that adjoining its code to $`O`$ preserves the invariant at depth $`d+1`$.

This hypothesis is **not proved**. The theorem `Packet.separation` takes it as an explicit argument. The countable ideal construction and the reduction of this hypothesis to a forcing condition (`Packet.extension_of_nonforcing`) are verified; the required forcing condition remains to be established.

## Build and verify

Install Git and [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
lake build
lake env lean -DwarningAsError=true Verify.lean
```

The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. The cache command downloads precompiled Mathlib dependencies. The build treats warnings as errors. [Verify.lean](Verify.lean) checks every module, including private declarations, for transitive axiom dependencies and prints the types of selected results. It permits only `propext`, `Classical.choice` and `Quot.sound`. This check does not discharge hypotheses in theorem statements.
