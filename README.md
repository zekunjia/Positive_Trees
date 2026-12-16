# Paths and perfect subtrees of positive binary trees

These Lean 4 proofs construct a countable Turing ideal satisfying $`\mathsf{P}^-\land\neg\mathsf{P}`$ and show that the finite cut analogues of both principles are equivalent to weak König’s lemma in every Turing ideal.

The results concern the following questions posed by Wei Wang in the [Tianyuan 2025 problem collection, §5 (arXiv version)][wang]:

- **Whether $`\mathsf{P}^-\Rightarrow\mathsf{P}`$ holds over $`\mathsf{RCA}_0`$.** The [model construction](#preservation-and-separation) gives a negative answer to [Problem 10][wang]. Every positive binary tree coded in the model has a coded sequence of pairwise distinct paths, but one computable tree containing at least three quarters of each level has no perfect subtree coded in the model.
- **How the implications change when dimension replaces measure.** For the [finite cut formulation of positive Hausdorff dimension](#finite-cuts), the analogues of $`\mathsf{P}^-`$, $`\mathsf{P}`$, $`\mathsf{P}^+`$ and $`\mathsf{WWKL}`$ are each equivalent to $`\mathsf{WKL}`$ in every Turing ideal. [Problem 11][wang] does not specify a notion of dimension.

A paper presenting these results and their proofs is in preparation.

## Notation and principles

We index bits from zero. A real is an infinite binary sequence. Write $`2^n`$ for the words of length $`n`$, or their number in numerical expressions. Two words are incompatible if neither extends the other.

A binary tree $`T\subseteq 2^{<\mathbb N}`$ is closed under initial segments. Its paths are the sequences $`X\in 2^{\mathbb N}`$ with $`X\upharpoonright n\in T`$ for every $`n`$. Write $`[T]`$ for the set of paths and $`[\sigma]`$ for the cylinder of sequences extending the finite word $`\sigma`$. The fair-coin measure of $`[\sigma]`$ is $`2^{-|\sigma|}`$.

- $`T`$ is **positive** if $`[T]`$ has positive fair-coin measure. Equivalently, for some $`k\in\mathbb N`$, every level satisfies $`|T\cap 2^n|\ge 2^{-k}2^n`$. Lean uses this level bound (`Positive`).
- A **perfect subtree** of $`T`$ is a nonempty tree $`S\subseteq T`$ in which every node has two incompatible extensions in $`S`$ (`PerfectInside`). It need not have positive measure.

Following [Barmpalias–Wang, §1.2][bw], we use the following notation.

| Principle | Statement | Lean definition |
| --- | --- | --- |
| $`\mathsf{P}^-`$ | Every positive tree $`T`$ has a single real coding a sequence $`(X_i)_{i\in\mathbb N}`$ of pairwise distinct members of $`[T]`$. | [`PMinus`](Positive_Trees/Model.lean#L10) |
| $`\mathsf{P}`$ | Every positive tree has a perfect subtree. | [`PPlain`](Positive_Trees/Model.lean#L14) |
| $`\mathsf{P}^+`$ | Every positive tree has a **positive** perfect subtree. | [`PPlus`](Positive_Trees/Model.lean#L18) |
| $`\mathsf{WWKL}`$ (weak weak König’s lemma) | Every positive tree has a path. | [`Domain.One`](Positive_Trees/Principles.lean#L31) with `Positive` |
| $`\mathsf{WKL}`$ (weak König’s lemma) | Every infinite binary tree has a path. | [`Domain.WKL`](Positive_Trees/Principles.lean#L28) |

We write $`\mathsf{WKL}`$ and $`\mathsf{WWKL}`$ for the principles and $`\mathsf{WKL}_0`$ and $`\mathsf{WWKL}_0`$ for the theories obtained by adding them to $`\mathsf{RCA}_0`$, respectively.

## Known results and open questions

Over $`\mathsf{RCA}_0`$, the base theory of recursive comprehension, the following implications hold [by Barmpalias–Wang, §1.2][bw]:

$$
\mathsf{WKL}\ \Longrightarrow\ \mathsf{P}^+\ \Longrightarrow\ \mathsf{P}
\ \Longrightarrow\ \mathsf{P}^-\ \Longrightarrow\ \mathsf{WWKL}.
$$

[Barmpalias and Wang][bw] credit the first implication to [Chong, Li, Wang and Yang][clwy] (see their [Proposition 2.2](https://arxiv.org/pdf/1808.06082v2#page=2), [Corollary 2.3(1)][clwy-perfect] and §3). In [Theorem 1.9][bw], Barmpalias and Wang construct $`\omega`$-models of $`\mathsf{RCA}_0`$ satisfying, respectively,

$$
\mathsf{WWKL}\land\neg \mathsf{P}^-,\qquad
\mathsf{P}\land\neg \mathsf{P}^+,\qquad
\mathsf{P}^+\land\neg \mathsf{WKL}.
$$

These three separations are from the literature. They rule out every adjacent converse except $`\mathsf{P}^-\Rightarrow\mathsf{P}`$, which [Barmpalias and Wang left open][bw-open]. The [separating ideal below](#positive-measure) rules out this last converse. Together, the four separations make every implication in the display strict, already among $`\omega`$-models.

**Why distinctness matters.** Allowing repetitions would make $`\mathsf{P}^-`$ equivalent to $`\mathsf{WWKL}`$: one path gives a constant sequence, and the first row of any sequence gives a path. Hirschfeldt, Jockusch and Schupp [proved in Theorem 7.18][hjs] that some $`\omega`$-model of $`\mathsf{WWKL}_0`$ fails $`\mathsf{P}`$ (their PSUB). As they note, Barmpalias and Wang also obtained this negative answer to [Chong et al., Question 4.1][clwy-question]. In fact, [Theorem 1.9(a)][bw] gives an $`\omega`$-model of $`\mathsf{WWKL}_0`$ in which even $`\mathsf{P}^-`$ fails. [Problem 10][wang] asks whether the principle providing a coded sequence of **pairwise distinct** paths for every positive tree implies $`\mathsf{P}`$ over $`\mathsf{RCA}_0`$.

## Main results in Lean

A **Turing ideal** $`J`$ (`IsIdeal`) is a nonempty collection of binary sequences closed under Turing reducibility and finite joins. In the $`\omega`$-model $`(\mathbb N,J)`$, the numbers are standard and the sets are the members of $`J`$. Such a model [satisfies $`\mathsf{RCA}_0`$ exactly when $`J`$ is a Turing ideal][ideal]. Thus the ideal constructed in Lean gives a countermodel, and by soundness

$$
\mathsf{RCA}_0+\mathsf{P}^-\ \nvdash\ \mathsf{P}.
$$

Lean verifies the existence and properties of the ideal. The inference by soundness uses standard model theory outside Lean.

An oracle computation can query the bits of a given real. A finite join codes finitely many reals in separate rows. A family is computably enumerable relative to an oracle if a program using that oracle halts exactly on codes of its members.

In a principle interpreted in $`J`$, both the input tree and the output must have codes in $`J`$ (`Domain.fromCodes`). A tree code decides membership of finite words. A sequence code $`G`$ gives all the bits $`X_i(r)=G(\langle i,r\rangle)`$ using `Nat.pair`. Having each $`X_i`$ separately in $`J`$ does not by itself supply such a code in $`J`$. Statements about individual trees and their path sets use ordinary Cantor space unless an ideal is specified. Lean names omit the common namespace.

### Positive measure

| Statement | Lean theorem |
| --- | --- |
| **Separation.** There is a countable Turing ideal $`J`$ satisfying $`\mathsf{P}^-\land\neg\mathsf{P}`$. | [`exists_pminus_not_pplain`](Positive_Trees/Separation.lean#L56) |
| **Counterexample.** The tree $`S`$ coded by `Small.code` is computable and $`4\lvert S\cap 2^n\rvert\ge 3\cdot 2^n`$ for every $`n`$. Its code is in $`J`$, but no code for a perfect subtree of $`S`$ is in $`J`$. | [`exists_pminus_witness`](Positive_Trees/Separation.lean#L43) |
| $`\mathsf{P}\Rightarrow\mathsf{P}^-`$ in every Turing ideal. The membership code of a perfect tree computes a sequence of distinct paths. | [`PPlain.minus`](Positive_Trees/Extraction.lean#L139), `Search.pathTable_computes` |
| **Countably many trees.** Given a positive tree $`W`$ and countably many positive trees $`T_i`$, there is a sequence of distinct paths through $`W`$ that computes such a sequence for each $`T_i`$, with a separate reduction for each $`i`$. | [`Translations.master`](Positive_Trees/Requests.lean#L34) |
| **[Nonuniformity](#why-the-reductions-cannot-be-uniform).** There is a uniformly computable list of trees, each of measure at least $`1/2`$, such that any oracle computing a single table of paths computes a perfect subtree $`R\subseteq S`$ with $`\mu([R])\ge 1/4`$. | [`table_preserves_measure`](Positive_Trees/Nonuniform.lean#L66) with $`k=1`$ |
| **[PA degrees](#pa-degrees-and-uniform-path-tables).** For each real $`q<1`$, some uniformly computable list of trees of measure at least $`q`$ admits a single oracle-computable table of paths exactly for oracles of PA degree. | [`pa_family`](Positive_Trees/PADegree.lean#L15) |
| **[Two prescribed prefixes](#two-prescribed-prefixes).** One of two words works at each index. Computing a selector for all indices is equivalent to having PA degree. | [`two_prefix_choice`](Positive_Trees/TwoPrefixChoice.lean#L85), [`pa_iff_two_prefix_selector`](Positive_Trees/TwoPrefixChoice.lean#L96) |
| **[Sharp measure threshold](#a-sharp-measure-threshold).** If a uniformly computable sequence of trees has $`\mu([T_i])>1/2`$ for each $`i`$, every finite list of programs fails to compute a binary diagonally noncomputable function on some common path table. For $`d`$ output values the threshold is $`1-1/d`$. | [`no_finite_binary_dnc_of_half_lt`](Positive_Trees/ExtractionThreshold.lean#L27), [`dnc_extraction_threshold`](Positive_Trees/ExtractionThreshold.lean#L40) |
| **[One oracle for all computable positive trees](#one-oracle-for-all-computable-positive-trees).** A single non-PA oracle $`G`$ computes a sequence of distinct paths through each such tree separately, yet for every $`q<1`$ some uniformly computable list of trees of measure at least $`q`$ has no $`G`$-computable path table. | [`universal_separate_choice`](Positive_Trees/Nonuniform.lean#L182) |

The same ideal also fails $`\mathsf{P}^+`$, $`\mathsf{WKL}`$ and the one-path principle for the [finite cut condition](#finite-cuts) ([`exists_pminus_separations`](Positive_Trees/Requests.lean#L68)). Indeed, each of these principles implies $`\mathsf{P}`$ in every Turing ideal (`IsIdeal.not_plain_consequences`).

To obtain $`\mathsf{P}^-`$ from $`\mathsf{P}`$, search the perfect subtree for a splitting node. Follow one successor to produce a path and repeat the construction above the other successor. The successive splits ensure that the paths are distinct.

Lean also verifies the other forward implications in the [chain above](#known-results-and-open-questions) for Turing ideals. Weak König’s lemma supplies a positive perfect subtree (`Domain.WKL.measure`, `Domain.flowMaps_of_ideal`, `Domain.fromCodes_plus`). Forgetting positivity gives $`\mathsf{P}^+\Rightarrow\mathsf{P}`$ (`PPlus.forget`). Reading row zero gives $`\mathsf{P}^-\Rightarrow\mathsf{WWKL}`$ (`PMinus.one`).

**Why preservation matters.** In the ideal of computable sets, $`\mathsf{P}^-`$ and $`\mathsf{P}`$ both fail (`computable_failure`). A separating ideal must contain a sequence code for every positive tree coded in it, yet omit every code of a perfect subtree of one fixed positive tree. The [preservation theorem below](#preservation-and-separation) allows the ideal to grow one sequence at a time.

### Finite cuts

A cut at height $`N`$ is a finite prefix-free set $`C`$ of nodes of $`T`$ of length at most $`N`$ such that every node at height $`N`$ extends some member of $`C`$. For $`s\in\mathbb Q`$ with $`0<s\le 1`$ and $`k\in\mathbb N`$, write $`B_{s,k}(T)`$ if at **every** height and for **every** such cut,

$$
\sum_{\sigma\in C} 2^{-\lceil s|\sigma|\rceil} \ \ge\ 2^{-k}.
$$

Here $`|\sigma|`$ is the length of $`\sigma`$. At $`s=1`$, existence of such a $`k`$ is equivalent to positive measure (`positive_iff_bound`). The condition `DimPos` means that $`B_{s,k}(T)`$ holds for some such $`s,k`$. We use this finite cut condition for the dimension analogue in [Problem 11][wang]. The classification below concerns Turing ideals. It does not establish equivalence over $`\mathsf{RCA}_0`$ or identify `DimPos` with an internal definition using arbitrary metric covers.

| Statement | Lean theorem |
| --- | --- |
| Replace “positive” throughout $`\mathsf{P}^-`$, $`\mathsf{P}`$, $`\mathsf{P}^+`$ and $`\mathsf{WWKL}`$ by “satisfies `DimPos`”, including for the output of $`\mathsf{P}^+`$. In every Turing ideal, **each resulting principle is equivalent to $`\mathsf{WKL}`$**. | [`Domain.ideal_classification`](Positive_Trees/Ideal.lean#L43) |
| Classically, if $`B_{s,k}(T)`$, some perfect subtree $`R`$ satisfies $`B_{s,k+1}(R)`$. Requiring such an $`R`$ coded in $`J`$ for every $`T`$ coded in $`J`$ and every admissible $`s,k`$ is equivalent to $`\mathsf{WKL}`$ in $`J`$. | [`Flow.positive_perfect`](Positive_Trees/Flow.lean#L392), [`Domain.ideal_preserve_bound_iff`](Positive_Trees/Ideal.lean#L52) |
| Each of the sequence and two perfect subtree principles for `DimPos` implies all three measure principles $`\mathsf{P}^-`$, $`\mathsf{P}`$ and $`\mathsf{P}^+`$ in $`J`$. | [`Domain.ideal_comparison`](Positive_Trees/Ideal.lean#L67) |

The first row only requires the output in the analogue of $`\mathsf{P}^+`$ to satisfy *some* bound. The second keeps the same exponent and at least half the original lower bound.

**Related work.** Closed choice on $`[0,1]`$ asks for a point of a nonempty closed subset given by an enumeration of basic open sets covering exactly its complement. Pauly and Fouché [showed in Corollary 47][pf-choice] that restricting the input to sets of positive or even full Hausdorff dimension leaves its Weihrauch degree unchanged. This is the degree of $`\mathsf{WKL}`$ under uniform computable reductions. The upper bound in [Theorem 39][pf-flow] uses closed choice on Cantor space to find a flow once a feasible positive root mass is fixed. In [Proposition 40][pf-half] they construct a flow retaining half the mass of a normalized input flow, with a support tree (the nodes of positive mass) decidable relative to the input flow. The classification here concerns finite cuts in Turing ideals; it does not require a uniform reduction.

- **Covers.** For fixed $`s,k`$, $`B_{s,k}(T)`$ is equivalent to requiring that in every countable cylinder cover of **all** of $`[T]`$, some finite partial sum of the same weights is at least $`2^{-k}`$ (`Content.bound_iff_partial`). This is a statement about ordinary Cantor space.
- **From weak König’s lemma.** A path through the tree of finite approximations codes a flow of nonnegative masses. The root has mass $`2^{-(k+1)}`$. Each node’s mass is the sum of its children’s masses, is at most its cut weight, and is zero off $`T`$. The nodes of positive mass form a perfect subtree satisfying $`B_{s,k+1}`$. The coding maps preserve membership in a Turing ideal (`Domain.WKL.preserve_bound`, `Domain.flowMaps_of_ideal`).
- **To weak König’s lemma.** Number positions from zero. A word belongs to the padded tree if its bits at positions $`4i+1`$, read in order, form a word of the input tree and all its bits at positions $`4i+3`$ are zero. The other bits are free. For an infinite input, the padded tree satisfies $`B_{1/2,0}`$ but has measure zero. Reading positions $`4i+1`$ of any path recovers an input path (`Padding.pad_bound`, `Padding.not_positive`, `Padding.reversal`).

**Why all paths matter.** The computable tree `unpack Diagonal.code` has at least three quarters of every level and hence satisfies $`B_{1,1}`$ (`Diagonal.code_bound`, `bound_one_iff`). It has neither a computable path nor a computable perfect subtree (`Diagonal.no_computable_path`, `Diagonal.no_computable_perfect`). Thus the empty family of cylinders covers all its paths in the computable ideal, but not its full path set. For the classical construction of positive effectively closed classes consisting entirely of Martin-Löf random sequences, see [Barmpalias–Wang, p. 7][bw-random].

## Further results

### Simultaneous choices of cylinders

At precision $`i`$, call a word $`\sigma`$ accurate for a positive tree $`T`$ if for every $`m`$, including zero, at least a fraction $`1-2^{-(i+3)}`$ of its extensions by $`m`$ bits belong to $`T`$. For each individual precision, such a word exists (`Density.individual`).

Fix a family $`F`$ specifying which Boolean tests on words, binary predicates, decision functions, word sequences and sequences of finite lists are available. A test need not define a tree. Under the five closure assumptions below, the following three principles are equivalent ([`Density.Family.simultaneous`](Positive_Trees/Density.lean#L71)):

1. For every available positive tree, there is **one available sequence of words** whose $`i`$th word is accurate at precision $`i`$ for all $`i`$.
2. For every available positive tree, there is **one available sequence of finite lists** $`C`$ such that for every $`i`$, some word in $`C(i)`$ is accurate at precision $`i`$. The sequence must work for all precisions at once.
3. For every available binary predicate $`H`$ on pairs of natural numbers, there is one available decision function $`D`$ satisfying $`D(e)=1\iff\exists t\, H(e,t)=1`$ for all $`e`$.

The equivalence persists when the first two principles are restricted to trees containing at least three quarters of every level and containing every word whose even positions are all one.

The closure assumptions (`Density.Family.Maps`) require the following transformations to preserve availability:

- For every available test, form `Density.failures`, recording each failure of the density inequality at a finite extension length.
- For every available decision table for which all searches terminate, form `Density.select`. At precision $`i`$ take the first accepted word in order of length and then lexicographically, with zero before one. A word of length $`n`$ and index $`j`$ at that length is accepted if the table returns zero at $`\langle i,\langle n,j\rangle\rangle`$.
- Replace each word in a sequence by its singleton list.
- Form the tree encoding $`H`$. For each $`e`$ with a witness, exclude words containing a full block of $`e+3`$ zeros beginning at the least $`t`$ with $`H(e,t)=1`$ (`Density.codingTree_iff`, `Density.blocked_iff`).
- From $`H`$ and a sequence of lists $`C`$, form the decision table obtained by searching for witnesses below the maximum word length in $`C(e+1)`$, with maximum zero for the empty list (`Density.maxLength`, `Density.decode`).

For lists satisfying the second principle on the tree encoding $`H`$, this bounded search decides whether a witness exists without identifying the accurate word (`Density.decode_correct`).

### Sequences of paths

- **Countably many trees.** In `Translations.master` above, the reduction for each $`T_i`$ prepends a fixed finite word to every path in the sequence through $`W`$. No uniform choice of these words is asserted (`Translations.exists_arrays`, `Translations.computes_translate`).
- **A unique accumulation point.** Suppose $`X_i`$ agrees with $`Y`$ on the first $`\ell_i`$ bits but disagrees before position $`\ell_{i+1}`$, where the lengths strictly increase. The sequence computes its tree of prefixes. Its paths are exactly the $`X_i`$ and $`Y`$, and $`Y`$ is their only accumulation point. For $`\ell_i=(i+1)(i+b)`$ with $`b\in\mathbb N`$, the level sizes have a primitive recursive lower bound tending to infinity (`Comb.tree_computes`, `Comb.path_set`, `Comb.unique_accumulation`, `Comb.effectively_proper`).

### Accumulation points and finite deletions

For $`K\subseteq 2^{\mathbb N}`$, let $`K^{(0)}=K`$ and let $`K^{(d+1)}`$ be the set of accumulation points of $`K^{(d)}`$. The following tests characterize when $`K^{(d)}`$ is infinite. A point is an accumulation point of a set if every cylinder containing it meets the set in infinitely many points. A clopen set is a finite union of cylinders.

Fix $`t\ge 2`$ colors, a rational threshold $`0<\eta<1`$, a length $`n`$ and a clopen set $`H`$ to exclude. Let $`E`$ be a family of clopen sets. Such sets can be coded by finite lists of words of a common length.

- **Depth zero.** Fix a coloring of Cantor space whose color classes are clopen. Independently and uniformly color each length-$`n`$ word. Select the points outside $`H`$ whose color agrees with that of their length-$`n`$ prefix. The selected set is clopen (`Packet.selection_clopen`). For every such coloring of Cantor space, the probability that the selected set is not in $`E`$ must be less than $`\eta`$.
- **Depth $`d+1`$.** For every $`m`$ and all sufficiently large $`L`$, the depth-$`d`$ test must still hold after adding any union of at most $`m`$ length-$`L`$ cylinders to $`H`$.
- **Eventual test at depth $`d`$.** With $`H=\varnothing`$, for every $`t,\eta`$ the depth-$`d`$ test must hold for all sufficiently large $`n`$ (`Packet.passes`).

Take $`E`$ to be the clopen sets meeting $`K`$. One may now allow **arbitrary** colorings of Cantor space, provided failure means precisely that the selected set is disjoint from $`K`$, whether or not it is clopen. This gives the same test at each depth (`Packet.hits_test`, `Hit.W`).

- The depth-$`d`$ test holds exactly when $`(1-1/t)^r<\eta`$, where $`r`$ counts the length-$`n`$ cylinders meeting $`K^{(d)}\setminus H`$ (`Hit.test_count`).
- The eventual test with clopen colorings, `Packet.passes (Packet.hits K) d`, holds exactly when $`K^{(d)}`$ is infinite (`Packet.hits_pass`). The arbitrary-coloring version `Hit.R` holds exactly when $`K^{(d+1)}\ne\varnothing`$ (`Hit.r_iff`), an equivalent condition (`iter_nonempty_iff`).

## Preservation and separation

Fix the computable tree $`S`$ coded by `Small.code`, constructed by diagonalizing against computable sequences of lists of equal-length words with small total cylinder measure (`Small.avoid`). This is a different tree construction from `Diagonal.code`. It is prefix closed, has no computable path and contains at least three quarters of each level (`Small.code_computes`, `Small.code_closed`, `Small.code_positive`, `Small.code_bound`, `Small.no_computable_path`).

For a finite set of binary oracles $`O`$, the invariant `Packet.invariant` at depth $`d`$ rules out any family of clopen sets which is computably enumerable relative to $`O`$, is closed upwards under clopen supersets, has every member meeting $`[S]`$, and passes the [eventual test with clopen colorings](#accumulation-points-and-finite-deletions) at depth $`d`$.

- **Initialization and exclusion.** The invariant holds for $`d=0`$ and $`O=\varnothing`$ (`Packet.initial`). At any depth it prevents $`O`$ from computing a perfect subtree of $`S`$ (`Packet.excludes`). In fact, the closure of any $`O`$-computable sequence of paths through $`S`$ has finite $`d`$th derivative. So does the path set of any pruned tree enumerable relative to $`O`$ whose paths all lie in $`[S]`$ (`Packet.array_rank`, `Packet.rank_ce`). Pruned means that every node extends to a path in the tree.
- **Preservation.** [`Packet.extension`](Positive_Trees/Separation.lean#L35) proves [`Packet.Extension`](Positive_Trees/Packet.lean#L52) for every $`S`$. Suppose the invariant holds at depth $`d`$ for $`O`$. For any positive tree $`T`$, there is a code $`G`$ for a sequence of pairwise distinct paths through $`T`$ such that the invariant holds at depth $`d+1`$ for $`O\cup\lbrace G\rbrace`$. The tree $`T`$ need not be computable from $`O`$.
- **The ideal.** The construction schedules every tree code computable at any stage. For each positive tree it adjoins a sequence code as above. Every positive tree coded in the union of the resulting increasing chain of Turing ideals therefore has a sequence code in the union. No stage computes a perfect subtree of $`S`$ (`Construction.serves`, `separation_witness_of_step`, `Packet.separation_witness`).

**Simultaneous preservation.** Given countably many triples $`(S_i,d_i,O_i)`$ as above, [`Packet.extension_many`](Positive_Trees/Separation.lean#L16) gives **one** code $`G`$ for a sequence of distinct paths through $`T`$. For each $`i`$, the invariant for $`S_i`$ holds at depth $`d_i+1`$ relative to $`O_i\cup\lbrace G\rbrace`$. The depths need not be bounded. The conclusion applies to each enlarged oracle set separately, not to their countable join.

Given countably many other positive trees $`C_k`$, [`Translations.master_preserving`](Positive_Trees/Requests.lean#L44) lets us choose the same $`G`$ so that, for each $`k`$, prefixing every row with a word $`w_k`$ gives a sequence of distinct paths through $`C_k`$. No uniform computation of $`w_k`$ from $`k`$ and $`G`$ is asserted.

**Example.** Given any sequence $`(C_k)`$ of positive trees, there is a code $`G`$ for a sequence of distinct paths through $`S`$ such that:

- For every $`k`$, $`G`$ computes a sequence of distinct paths through $`C_k`$.
- $`G`$ computes no perfect subtree of $`S`$.
- The closure of the range of every $`G`$-computable sequence of paths through $`S`$ has only finitely many accumulation points.

For [`separate_choices`](Positive_Trees/Nonuniform.lean#L34), take $`T=S`$ and repeat the triple $`(S,0,\varnothing)`$ in `Translations.master_preserving`. Here $`G`$ may depend on the list. The last two conclusions follow from `Packet.excludes` and `Packet.array_rank` at depth one.

### Why the reductions cannot be uniform

A list of trees $`(C_i)`$ is uniformly computable if one algorithm decides $`\sigma\in C_i`$ given $`i,\sigma`$. A *table of paths* is one real coding the bits $`Y_i(r)`$ by pairs $`(i,r)`$, where $`Y_i\in[C_i]`$ for every $`i`$.

**Quantitative form.** Fix a computable tree $`T`$ and a [finite cut bound](#finite-cuts) $`B_{s,k}(T)`$. There is a uniformly computable list $`(C_i)`$ with $`\mu([C_i])\ge 1/2`$ for all $`i`$ such that, for **any** paths $`Y_i\in[C_i]`$, every oracle computing just $`i\mapsto Y_i(0)`$ computes a perfect subtree $`R\subseteq T`$ satisfying $`B_{s,k+1}(R)`$ ([`first_bits_preserve_bound`](Positive_Trees/Nonuniform.lean#L49)). The list may depend on $`T,s,k`$.

At $`s=1`$, if $`\mu([T])\ge 2^{-k}`$, a single table of paths therefore suffices to compute $`R`$ with $`\mu([R])\ge 2^{-(k+1)}`$ ([`table_preserves_measure`](Positive_Trees/Nonuniform.lean#L66)). This retains half the **given lower bound**, not necessarily half the actual measure. For the fixed tree $`S`$, [`Small.code_bound`](Positive_Trees/Small.lean#L144) gives $`4\lvert S\cap 2^n\rvert\ge 3\cdot 2^n`$ at every level, hence $`\mu([S])\ge 3/4`$ by [`Fair.measure_ge_of_levels`](Positive_Trees/RandomStep.lean#L67). In particular, the level bound holds for $`k=1`$, yielding $`\mu([R])\ge 1/4`$. For a computable positive tree, fixing any such $`k`$ gives [`uniform_paths_compute_perfect`](Positive_Trees/Nonuniform.lean#L83); no algorithm for finding $`k`$ is assumed.

**Proof.** The [flow construction](#finite-cuts) gives a computable infinite binary tree $`U`$ such that every path through it computes a perfect subtree with the asserted bound ([`ChoiceTree.flow_instance_of_bound`](Positive_Trees/FlowChoice.lean#L18)). Apply the half-measure construction of [Dorais, Dzhafarov, Hirst, Mileti and Shafer, Theorem 4.1][ddhms], with a different tie convention. For the underlying parallel binary choice argument see [Brattka and Gherardi, Theorem 8.2][bg].

Index the trees by finite binary words $`\sigma`$. Call a word *live* if it has arbitrarily long extensions in $`U`$. At stage $`m`$, check for each bit $`b`$ whether $`\sigma b`$ has an extension in $`U`$ by $`m`$ bits. At the first failure forbid that bit, breaking ties by forbidding zero, and ignore later failures. Put the empty word in $`C_\sigma`$ and admit a nonempty word of length $`n`$ if its first bit was not forbidden at any stage $`m<n`$. This gives a single decision procedure for all the trees and leaves at least one whole first-bit cylinder.

At a live word only a nonlive child can be forbidden, and every nonlive child is eventually detected. Starting at the root, repeatedly append $`Y_\sigma(0)`$ to the current word $`\sigma`$. This computes a path through $`U`$ from the first bits alone ([`ChoiceTree.encode_path`](Positive_Trees/HalfChoice.lean#L138)).

For the positive-measure conclusion alone, one can instead use the computably bounded tree of approximations in [Chong, Li, Wang and Yang, Corollary 2.3(1) and the preceding proof][clwy-perfect]. Encode each coordinate by a binary block of positive length fixed by its computable bound. A partial block can be tested by finite search over its completions.

**One list and one oracle.** For $`T=S`$, [`nonuniform_choices`](Positive_Trees/Nonuniform.lean#L130) gives a uniformly computable list of trees of measure at least $`1/2`$ for which no oracle avoiding perfect subtrees of $`S`$ can compute even one path per tree uniformly. The combined corollary [`separate_but_not_uniform`](Positive_Trees/Nonuniform.lean#L151) gives this list and a single $`G`$ satisfying all three conclusions of the example. For each $`i`$, some finite word $`w_i`$ prefixed to every row of $`G`$ yields a $`G`$-computable sequence of distinct paths through $`C_i`$. But $`G`$ cannot compute suitable words uniformly in $`i`$: prefixing row zero would give a single table of paths.

This distinction matters for Problem 10. Sequential weak weak König’s lemma asks for one coded sequence choosing a path from each tree on a given list of positive trees. Over $`\mathsf{RCA}_0`$ it implies $`\mathsf{WKL}`$ even when every tree on the list is required to have measure at least $`1/2`$ [by Dorais et al., Theorem 4.1(2) and its proof][ddhms]. In contrast, $`\mathsf{P}^-`$ gives a sequence of distinct paths for each tree separately. A Turing ideal need not contain the countable join of those sequences.

### Proof of preservation

Adjoining almost any single real, with respect to fair-coin measure, preserves the invariant at the same depth (`RandomInvariant.step`). A countable intersection of sets of measure one still has measure one. Thus, at each finite step, almost every next path preserves all the invariants and differs from the paths already chosen. This finite construction alone does not control computations from a code for the whole sequence.

In the Lean proof, each forcing condition fixes a finite list of actual paths and a compact set of positive measure for subsequent choices (`Stem.initial_many`). A completion keeps that list and takes every later row from the compact set. Below the initial condition a further requirement keeps the list free of repetitions and preserves each old invariant when its entries are adjoined as oracles. Fix one triple $`(S,d,O)`$. Suppose a condition forces a program using $`O`$ and the sequence code to enumerate a family violating its invariant at depth $`d+1`$. The proof constructs a family enumerable using just $`O`$ and the finite list. This family fails the eventual test at depth $`d`$. For each clopen set omitted from this family, one can restrict the compact set so that the program also omits that clopen set on every completion. A single positive lower bound on the measure of the restriction works for all these omissions (`Packet.Program.transfer_step`).

The key is to retain enough such restrictions after extending the finite list (`Stem.refine_mix`). A finite selection argument bounds the number of exceptional cylinders independently of the fine level (`LabelSelection.select`). The extra deletion step in the depth-$`d+1`$ test then contradicts the forced assertion (`Packet.cannot_pass`). Enumerating the programs for all the triples together and extending the finite lists to arbitrary lengths yields the desired sequence code (`Stem.generic_many`).

The separate characterization `Packet.nonforcing_iff_scheduled` requires an additional [agreement and departure pattern](#sequences-of-paths). The separation does not assume that stronger form of preservation.

## PA degrees and uniform path tables

An oracle has **PA degree** if it computes a path through every infinite computable binary tree ([`PADegree`](Positive_Trees/PADefs.lean#L11)). The Lean statements allow a set of oracle tapes (`Tapes`); an ordinary real oracle $`A`$ is represented by the singleton containing its bit function (`tape`).

**Path table characterization** ([`pa_family`](Positive_Trees/PADegree.lean#L15)). For every real $`q<1`$ there is a uniformly computable list $`(C_e)`$ of binary trees, each with $`\mu([C_e])\ge q`$, such that an oracle computes a single table of paths through this list **if and only if it has PA degree**.

The same list works for **all** computable positive trees. In fact, for any computable $`T`$ satisfying $`B_{s,k}(T)`$, a PA oracle computes a path through the corresponding tree of flow codes and hence a perfect subtree $`R\subseteq T`$ satisfying $`B_{s,k+1}(R)`$ ([`PADegree.perfect_of_bound`](Positive_Trees/PADegree.lean#L41)).

**Proof.** Fix a standard enumeration $`(\varphi_e)`$ of the partial computable functions on the natural numbers. Lean uses Mathlib’s `Nat.Partrec.Code` numbering. A **diagonally noncomputable function** with range bounded by $`d`$ is a total function $`f:\mathbb N\to\{0,\ldots,d-1\}`$ such that $`f(e)\ne\varphi_e(e)`$ whenever $`\varphi_e(e)`$ is defined ([`FiniteDNC`](Positive_Trees/PADefs.lean#L16)).

Choose $`m\ge 1`$ with $`1-2^{-m}\ge q`$ and put $`d=2^m`$. Only $`m`$ is needed to compute the list. Admit every word of length less than $`m`$ to $`C_e`$. For a word of length $`n\ge m`$, use the stage-$`n`$ approximation to $`\varphi_e(e)`$ (`Nat.Partrec.Code.evaln`). Reject the word exactly when this approximation returns the integer represented by the first $`m`$ bits of the word, most significant bit first. Rejection persists under extension. At most one length-$`m`$ cylinder is removed from the path set.

Given a table, read the first $`m`$ bits of row $`e`$ as $`f(e)`$. If $`f(e)=\varphi_e(e)`$, every sufficiently long prefix of that row would be rejected. Conversely, write each $`f(e)`$ in exactly $`m`$ bits and append zeros forever. This gives the equivalence between computing a table and computing a $`d`$-valued diagonally noncomputable function ([`dnc_family`](Positive_Trees/PAFamily.lean#L226)).

For every fixed $`d\ge 2`$, computing such a function characterizes PA degree ([`pa_iff_finite_dnc`](Positive_Trees/FiniteDNC.lean#L87); [Jockusch, Theorem 5][jockusch], proof credited to Friedberg; [Brattka, Hendtlass and Kreuzer, Proposition 6.1][bhk]). The proof in Lean reduces the range to two values. In the binary case ([`pa_iff_binary_dnc`](Positive_Trees/PABinary.lean#L134)), the tree of finite approximations to diagonally noncomputable functions gives one direction. For the converse, a binary diagonally noncomputable function can avoid any given partial computable function ([`FiniteDNC.avoid`](Positive_Trees/DNC.lean#L14)). Apply this to the search for a child with no arbitrarily long extensions. Avoiding the child found by the search gives a path.

When $`q>1/2`$, either constant sequence of first bits is possible ([`constant_first_bits`](Positive_Trees/PADegree.lean#L52)), so first bits alone cannot impose the PA-degree obstruction.

For the obstruction at measure $`1/2`$, see [Dorais et al., proof of Proposition 4.5][ddhms-pa]; for the exclusion of a small cylinder, compare [Brattka et al., proof of Lemma 7.4][bhk-cylinder].

### Finite lists of oracle programs

Fix $`m\ge 1`$ and use the specific trees $`C_e`$ defined above ([`DNCFamily.codes`](Positive_Trees/PAFamily.lean#L116)). A path table $`Y`$ has row $`Y_e\in[C_e]`$ for every $`e`$. An oracle program $`p`$ **succeeds** on $`Y`$ if $`p^Y`$ is a total binary diagonally noncomputable function ([`ComputesBinaryDNC`](Positive_Trees/BinaryChoice.lean#L12)). Programs may be partial and have no oracle other than the table ([`Packet.Program`](Positive_Trees/FrameBridge.lean#L12)).

Every path table admits a successful program ([`table_binary_dnc`](Positive_Trees/BinaryChoice.lean#L33)). Can the program be chosen from a fixed finite list?

- For $`m=1`$, **one program suffices**: on input $`e`$, return the first bit of row $`e`$ ([`binary_candidate`](Positive_Trees/BinaryChoice.lean#L19)).
- For $`m\ge 2`$, **no finite list suffices**. For every finite list of programs there is a single path table on which all of them fail ([`no_finite_dnc_candidates`](Positive_Trees/FiniteCandidates.lean#L265)). This holds even if the program may be chosen from the list noncomputably.

The second statement follows from [Higuchi and Kihara, Corollary 70][hk]; see also [Khan and Miller, Theorem 3.2][km]. Since $`3\le 2^m`$, the zero-padding construction uniformly turns any three-valued diagonally noncomputable function into a path table. A finite list working for all tables would thus convert every such function to a binary one using finitely many programs, contrary to those results. For the single-program case, see [Jockusch, Theorem 6][jockusch].

Lean proves the finite-list statement directly. It suffices to consider zero-padded tables using four block values. If a finite list worked on every such table extending a given valid prefix, a diagonal argument would give a valid extension of that prefix on which one program necessarily fails. Removing that program and repeating leaves an empty list on a nonempty class of tables.

### Two prescribed prefixes

Write $`C^m_e`$ for the tree at index $`e`$ in the block construction of length $`m`$ above. Fix $`m\ge 1`$ and an array $`G`$ of pairwise distinct binary sequences. For each $`e`$ allow just two words, $`0^m`$ and $`0^{m-1}1`$. A bit $`b`$ works at $`e`$ if prefixing $`0^{m-1}b`$ to **every** row of $`G`$ gives a sequence of distinct paths through $`C^m_e`$.

The first $`m`$ bits then represent $`b`$, independently of the row. Thus $`b`$ fails exactly when $`\varphi_e(e)`$ converges to $`b`$ ([`TwoPrefixChoice.solution_iff`](Positive_Trees/TwoPrefixChoice.lean#L40)). For each $`e`$, at least one bit works simultaneously for all positive lengths and all such arrays ([`two_prefix_choice`](Positive_Trees/TwoPrefixChoice.lean#L85)).

A **selector** is a function $`f:\mathbb N\to\{0,1\}`$ choosing a working bit at every index. For any fixed pair $`m,G`$ as above, the selectors are exactly the binary diagonally noncomputable functions ([`TwoPrefixChoice.selector_iff`](Positive_Trees/TwoPrefixChoice.lean#L60)). The same characterization holds for selectors required to work for all such pairs at once ([`TwoPrefixChoice.uniform_iff`](Positive_Trees/TwoPrefixChoice.lean#L70)). Hence:

- An oracle computes one selector valid for all these lengths and arrays exactly when it has PA degree ([`pa_iff_two_prefix_selector`](Positive_Trees/TwoPrefixChoice.lean#L96)). A non-PA oracle cannot compute a selector even for one fixed pair $`m,G`$ ([`no_two_prefix_selector_of_not_pa`](Positive_Trees/TwoPrefixChoice.lean#L101)).
- Every unrestricted path table for $`(C^m_e)_e`$ computes a selector valid for all lengths and arrays ([`table_two_prefix_selector`](Positive_Trees/TwoPrefixChoice.lean#L108)). For $`m\ge 2`$ and any finite list of programs, however, there is one such table on which no listed program computes a selector for **any** positive target length and array of distinct rows ([`no_finite_two_prefix_candidates`](Positive_Trees/TwoPrefixChoice.lean#L117)). Only the input table is available as an oracle.

### One oracle for all computable positive trees

[`universal_separate_choice`](Positive_Trees/Nonuniform.lean#L182) gives a single code $`G`$ for a sequence of pairwise distinct paths through $`S`$ with the following properties.

- For **every computable positive tree** $`T`$, some finite word $`w_T`$ prefixed to every row of $`G`$ gives a $`G`$-computable sequence of pairwise distinct paths through $`T`$.
- $`G`$ has non-PA degree and computes no perfect subtree of $`S`$. The closure of the range of every $`G`$-computable sequence of paths through $`S`$ has only finitely many accumulation points.
- For **every real** $`q<1`$, there is a uniformly computable list $`(C_i)`$ as in the path table characterization, with $`\mu([C_i])\ge q`$. The same $`G`$ solves each $`C_i`$ separately by prefixing, but computes neither a table of paths through the list nor a sequence of suitable prefix words.

**Proof.** List the computable tree codes, replacing any code that does not give a positive tree by the code of $`S`$. This uses countability, not an effective enumeration. Apply `Translations.master_preserving` once as in the [example above](#preservation-and-separation). The resulting $`G`$ cannot have PA degree, since a PA oracle computes a perfect subtree of $`S`$.

With $`G`$ fixed, take any real $`q<1`$ and apply `pa_family` with lower bound $`\max(q,1/2)`$. Each tree on the resulting list is computable and positive, so the first conclusion applies to it. A $`G`$-computable table would imply that $`G`$ has PA degree. A $`G`$-computable sequence of suitable words would give such a table by prefixing row zero.

## A sharp measure threshold

**Binary case.** Let $`(T_i)`$ be any uniformly computable sequence of binary trees with $`\mu([T_i])>1/2`$ for **each** $`i`$. For every finite list of oracle programs, there is a single table $`Y`$, with $`Y_i\in[T_i]`$ for all $`i`$, from which none of the listed programs computes a binary diagonally noncomputable function ([`no_finite_binary_dnc_of_half_lt`](Positive_Trees/ExtractionThreshold.lean#L27)). No common positive margin above $`1/2`$ is required. At equality the one-bit family above admits one program.

**Finite ranges.** Fix $`d\ge 2`$ and put $`t_d=1-1/d`$. Write $`\mathrm{DNC}_d`$ for the class of diagonally noncomputable functions with values below $`d`$. A list **covers** a family of trees if, for every path table $`Y`$, some listed program with sole oracle $`Y`$ computes a member of $`\mathrm{DNC}_d`$ ([`ComputesDNC`](Positive_Trees/DNCPrograms.lean#L12)). The program may depend on the table.

For any real $`q`$, there exists a uniformly computable family of positive binary trees of path measure at least $`q`$ each, covered by a finite list, **if and only if**

$$
q<t_d \quad\text{or}\quad (q=t_d \text{ and } d \text{ is a power of two}).
$$

In every affirmative case one program suffices for a suitable family ([`dnc_extraction_threshold`](Positive_Trees/ExtractionThreshold.lean#L40), [`dnc_extractor_family`](Positive_Trees/SharpExample.lean#L73)). In the other direction, no finite list covers any uniformly computable family in which every row has measure strictly above $`t_d`$. If $`d`$ is not a power of two, the weak inequality $`\mu([T_i])\ge t_d`$ already suffices for this impossibility ([`no_finite_dnc_above_threshold`](Positive_Trees/ExtractionThreshold.lean#L14)).

**Why the threshold occurs.** Suppose a finite list covers such a family. On input $`e`$, consider $`n\times n`$ binary arrays specifying the first $`n`$ bits of the first $`n`$ rows. Mark an array with each output below $`d`$ witnessed by a bounded simulation of a listed program on input $`e`$ using only the specified bits. Give it all marks if a bounded search witnesses a row prefix outside its tree. These are computable finite tests. For each infinite table, either a row leaves its tree or a listed program succeeds. In both cases a finite set of bits witnesses a mark that persists at all later stages. Compactness of the space of all binary tables gives one stage $`n`$ at which every array has a mark.

Consider products $`\prod_{i<n} A_i`$ where each $`A_i`$ contains more than $`t_d 2^n`$ words of length $`n`$. Any $`d`$ such products intersect: in each row the union of the excluded sets contains fewer than $`2^n`$ words. Hence there is a mark that occurs somewhere in **every** such product. Otherwise, choosing one product missing each mark gives an intersection with no mark. Search for a stage and such a mark on input $`e`$. At an index $`e`$ of this search, the chosen mark equals $`\varphi_e(e)`$.

Now take $`A_i`$ to consist of the words $`w`$ of length $`n`$ with $`\mu([T_i]\cap[w])>0`$. Their proportion is at least $`\mu([T_i])`$. It is dyadic, so it cannot equal $`t_d`$ unless $`d`$ is a power of two. Thus this product contains an array with the chosen mark. No row prefix in the array has been rejected, so an actual program gives the forbidden answer on every extension.

In each affected row choose an extension $`v`$ of the selected word such that $`\mu([T_i]\cap[v])/\mu([v])>t_d`$. This is possible by density because the selected cylinder carries positive path measure. Pass to the trees of suffixes above these prefixes and leave the other rows unchanged. Only finitely many words need to be stored, so the new family is uniformly computable. Prepending the words converts any new table into an old one on which the identified program fails. Composing the remaining programs with this conversion gives a shorter covering list. Iteration is impossible since the product is nonempty.

**Examples attaining the bound.** For $`q<t_d`$ choose $`r,b`$ with $`b>0`$, $`2^r\le db`$ and $`1-b/2^r\ge\max(q,1/4)`$. For large $`r`$ one may take $`b=\lfloor 2^r/d\rfloor+1`$. Label the length-$`r`$ block representing $`k`$ by $`\lfloor k/b\rfloor`$. In row $`e`$ exclude the blocks labelled $`\varphi_e(e)`$ if that value is defined. The stage construction removes at most $`b`$ cylinders per row. Reading the labels computes a member of $`\mathrm{DNC}_d`$ on every table. When $`d=2^r`$, taking $`b=1`$ attains equality.

**Why uniform computability matters.** There is a sequence of individually computable trees, each of path measure at least $`5/8`$, for which one program works on every path table ([`individual_trees_extractor`](Positive_Trees/NonuniformFamily.lean#L133)). Divide the eight three-bit words into classes $`A,B,C`$ of sizes $`3,2,3`$. In row $`e`$ forbid $`C`$ if $`\varphi_e(e)`$ is undefined, $`A`$ if it is zero, and $`B`$ otherwise. Output $`0`$ on $`A`$ and $`1`$ on $`B`$. On $`C`$ wait for $`\varphi_e(e)`$, returning $`1`$ if it is zero and $`0`$ otherwise. The wait terminates on every valid table. Each tree is computable from its finite forbidden list, but the sequence is not uniformly computable.

**Related results.** For the half-measure construction see [Dorais et al., Theorem 4.1][ddhms]. For one application of probabilistic choice, compare [Brattka, Gherardi and Hölzl, proof of Theorem 10.1][bgh] and [Brattka, Hendtlass and Kreuzer, Lemma 7.12][bhk-threshold]. The latter treats the problem of choosing one of $`d`$ values when at most one is excluded; [their Theorem 5.2][bhk-parallel] relates countably many such choices to bounded diagonal noncomputability. See also [Higuchi and Kihara, Proposition 79][hk-parallel]. A nonreduction for one application does not by itself rule out a reduction using countably many applications. For the elimination of a finite list on a closed class, compare [Greenberg, Miller and Nies, Lemma 2.6 in the preprint][gmn]. Here the argument uses positive-measure cylinders so that restriction preserves the required row bounds after further extension.

## Build and verify

Install Git and [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
lake build
lake env lean -DwarningAsError=true Verify.lean
lake env leanchecker --fresh Positive_Trees
```

The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. The cache command downloads precompiled Mathlib dependencies. The build treats warnings as errors. [Verify.lean](Verify.lean) checks that each source module is publicly imported and included in the audit with its private declarations. It prints selected theorem types and checks transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. The last command replays the compiled proofs in a fresh Lean kernel.

## References

- **[Wang][wang].** Wei Wang, §5, Problems 10–11, in George Barmpalias et al., *Open Problems in Computability Theory and Descriptive Set Theory*. Tianyuan Workshop problem collection, [arXiv:2507.03972v1](https://arxiv.org/abs/2507.03972v1) (2025).
- **[Barmpalias–Wang][bw].** George Barmpalias and Wei Wang, [*Pathwise-randomness and models of second-order arithmetic*](https://doi.org/10.1016/j.ic.2024.105181), *Information and Computation* **299** (2024), 105181. Section, theorem and page references use [arXiv:2104.12066v8](https://arxiv.org/abs/2104.12066v8).
- **[Brattka–Gherardi][bg].** Vasco Brattka and Guido Gherardi, [*Weihrauch degrees, omniscience principles and weak computability*](https://doi.org/10.2178/jsl/1294170993), *The Journal of Symbolic Logic* **76** (2011), 143–176. Theorem 8.2 in [arXiv:0905.4679v2](https://arxiv.org/abs/0905.4679v2).
- **[Brattka, Gherardi and Hölzl][bgh].** Vasco Brattka, Guido Gherardi and Rupert Hölzl, [*Probabilistic computability and choice*](https://doi.org/10.1016/j.ic.2015.03.005), *Information and Computation* **242** (2015), 249–286. Theorem 10.1 in [arXiv:1312.7305v3](https://arxiv.org/abs/1312.7305v3).
- **[Brattka, Hendtlass and Kreuzer][bhk].** Vasco Brattka, Matthew Hendtlass and Alexander P. Kreuzer, [*On the uniform computational content of computability theory*](https://doi.org/10.1007/s00224-017-9798-1), *Theory of Computing Systems* **61** (2017), 1376–1426. Theorem 5.2, Proposition 6.1 and Lemmas 7.4 and 7.12 in [arXiv:1501.00433v5](https://arxiv.org/abs/1501.00433v5).
- **[Chong et al.][clwy].** C. T. Chong, Wei Li, Wei Wang and Yue Yang, *On the computability of perfect subsets of sets with positive measure*, *Proceedings of the American Mathematical Society* **147** (2019), 4021–4028. See [arXiv:1808.06082v2](https://arxiv.org/abs/1808.06082v2), §§2–4.
- **[Dorais et al.][ddhms].** François G. Dorais, Damir D. Dzhafarov, Jeffry L. Hirst, Joseph R. Mileti and Paul Shafer, [*On uniform relationships between combinatorial problems*](https://doi.org/10.1090/tran/6465), *Transactions of the American Mathematical Society* **368** (2016), 1321–1359. Theorem 4.1 and Proposition 4.5 in [arXiv:1212.0157v5](https://arxiv.org/abs/1212.0157v5).
- **[Greenberg, Miller and Nies][gmn].** Noam Greenberg, Joseph S. Miller and André Nies, [*Highness properties close to PA completeness*](https://doi.org/10.1007/s11856-021-2200-7), *Israel Journal of Mathematics* **244** (2021), 419–465. Lemma 2.6 in [arXiv:1912.03016v1](https://arxiv.org/abs/1912.03016v1), Lemma 2.7 in the [authors’ later version](https://people.math.wisc.edu/~jsmiller8/Papers/NearPA.pdf#page=12).
- **[Higuchi and Kihara][hk].** Kojiro Higuchi and Takayuki Kihara, [*Inside the Muchnik degrees II: The degree structures induced by the arithmetical hierarchy of countably continuous functions*](https://doi.org/10.1016/j.apal.2014.03.001), *Annals of Pure and Applied Logic* **165** (2014), 1201–1241. Corollary 70 and Proposition 79 in [arXiv:1309.1937v1](https://arxiv.org/abs/1309.1937v1).
- **[Hirschfeldt, Jockusch and Schupp][hjs].** Denis R. Hirschfeldt, Carl G. Jockusch Jr. and Paul E. Schupp, [*Coarse computability, the density metric, Hausdorff distances between Turing degrees, perfect trees, and reverse mathematics*](https://doi.org/10.1142/S0219061323500058), *Journal of Mathematical Logic* **24** (2024), 2350005. Theorem 7.18 in [arXiv:2106.13118v1](https://arxiv.org/abs/2106.13118v1).
- **[Jockusch][jockusch].** Carl G. Jockusch Jr., *Degrees of functions with no fixed points*, in *Logic, Methodology and Philosophy of Science VIII*, Studies in Logic and the Foundations of Mathematics **126** (1989), 191–201. See also [Dorais, Hirst and Shafer, introduction](https://arxiv.org/pdf/1401.3823v2#page=1).
- **[Khan and Miller][km].** Mushfeq Khan and Joseph S. Miller, [*Forcing with bushy trees*](https://doi.org/10.1017/bsl.2017.12), *The Bulletin of Symbolic Logic* **23** (2017), 160–180. Theorem 3.2 in [arXiv:1503.08870v2](https://arxiv.org/abs/1503.08870v2).
- **[Pauly and Fouché][pf-choice].** Arno Pauly and Willem L. Fouché, [*How constructive is constructing measures?*](https://doi.org/10.4115/jla.2017.9.c3), *Journal of Logic & Analysis* **9**:c3 (2017), 1–30. Theorem 39, Proposition 40 and Corollary 47 in the published version.
- **[Anglès d’Auriac et al.][ideal].** Paul-Elliot Anglès d’Auriac, Peter A. Cholak, Damir D. Dzhafarov, Benoît Monin and Ludovic Patey, [*Milliken’s tree theorem and its applications: a computability-theoretic perspective*](https://doi.org/10.1090/memo/1457), *Memoirs of the American Mathematical Society* **293** (2024), no. 1457. Lemma 2.10(1) in [arXiv:2007.09739v2](https://arxiv.org/abs/2007.09739v2).

[ideal]: https://arxiv.org/pdf/2007.09739v2#page=21
[bgh]: https://arxiv.org/pdf/1312.7305v3#page=27
[bhk-parallel]: https://arxiv.org/pdf/1501.00433v5#page=13
[bhk-threshold]: https://arxiv.org/pdf/1501.00433v5#page=19
[gmn]: https://arxiv.org/pdf/1912.03016v1#page=11
[hk-parallel]: https://arxiv.org/pdf/1309.1937v1#page=30
[hk]: https://arxiv.org/pdf/1309.1937v1#page=28
[km]: https://arxiv.org/pdf/1503.08870v2#page=4
[hjs]: https://arxiv.org/pdf/2106.13118v1#page=49
[bw-open]: https://arxiv.org/pdf/2104.12066v8#page=24
[pf-choice]: https://cronfa.swan.ac.uk/Record/cronfa36010/Download/0036010-08122017133427.pdf#page=22
[pf-flow]: https://cronfa.swan.ac.uk/Record/cronfa36010/Download/0036010-08122017133427.pdf#page=17
[pf-half]: https://cronfa.swan.ac.uk/Record/cronfa36010/Download/0036010-08122017133427.pdf#page=18
[wang]: https://arxiv.org/html/2507.03972v1#S5
[bg]: https://arxiv.org/pdf/0905.4679v2#page=28
[bhk]: https://arxiv.org/pdf/1501.00433v5#page=15
[bhk-cylinder]: https://arxiv.org/pdf/1501.00433v5#page=18
[clwy-perfect]: https://arxiv.org/pdf/1808.06082v2#page=3
[ddhms]: https://arxiv.org/pdf/1212.0157v5#page=15
[ddhms-pa]: https://arxiv.org/pdf/1212.0157v5#page=17
[jockusch]: https://doi.org/10.1016/S0049-237X(08)70045-4
[bw]: https://arxiv.org/pdf/2104.12066v8#page=5
[bw-random]: https://arxiv.org/pdf/2104.12066v8#page=7
[clwy]: https://arxiv.org/pdf/1808.06082v2#page=6
[clwy-question]: https://arxiv.org/pdf/1808.06082v2#page=8
