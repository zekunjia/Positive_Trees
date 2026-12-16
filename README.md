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
| **[Sharp measure threshold](#a-sharp-measure-threshold).** If a uniformly computable sequence of trees has $`\mu([T_i])>1/2`$ for each $`i`$, every finite list of programs fails to compute a binary diagonally noncomputable function on some common path table. For $`d\ge2`$ output values the threshold is $`1-1/d`$. | [`no_finite_binary_dnc_of_half_lt`](Positive_Trees/ExtractionThreshold.lean#L27), [`dnc_extraction_threshold`](Positive_Trees/ExtractionThreshold.lean#L40) |
| **[Individually computable and arbitrary trees](#individually-computable-and-arbitrary-trees).** If the trees need not be uniformly computable, the threshold for $`d\ge2`$ output values is $`1-1/(d+1)`$. It is attained exactly when $`d+1`$ is a power of two. | [`individual_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L34), [`arbitrary_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L11) |
| **[Separators at the uniform threshold](#separators-at-the-uniform-threshold).** Suppose a finite list covers a uniformly computable family with row measures at least $`t_d=1-1/d`$. One weak truth-table reduction computes the halting set from every set containing all indices of measure $`t_d`$ and omitting all indices of measure one. | [`BoundedUse.uniform_endpoint_separator`](Positive_Trees/WttSeparator.lean#L94), [`BoundedUse.full_rows_wtt`](Positive_Trees/WttDegrees.lean#L19) |
| **[Separators of a fixed family](#separators-of-a-fixed-family).** Every separator has Turing degree $`0'`$ if only finitely many rows have measure strictly between $`t_d`$ and $`1`$, and the separators realize exactly the degrees at least $`0'`$ otherwise. | [`separator_degree_iff`](Positive_Trees/SeparatorDegrees.lean#L167) |
| **[Degrees of the exact-measure set](#degrees-of-the-exact-measure-set).** For $`d=2^r\ge2`$, the possible degrees are exactly those of $`\Pi^0_2`$ sets computing the halting set, for Turing and weak truth-table reducibility separately. | [`endpoint_degree_iff`](Positive_Trees/EndpointDegrees.lean#L112), [`BoundedUse.endpoint_wtt_degree_iff`](Positive_Trees/WttDegrees.lean#L68) |
| **[Exact measure and finite saturation](#exact-measure-and-finite-saturation).** The exact-measure and finitely saturated indices can have degrees $`0'`$ and $`0''`$, respectively, even with one extractor. The possible pairs are classified below. | [`joint_degree_iff`](Positive_Trees/JointDegrees.lean#L73), [`exact_first_saturated_second`](Positive_Trees/SaturatedDegrees.lean#L42) |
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
- Every path table for $`(C^m_e)_e`$ computes, by a program that may depend on the table, a selector valid for all lengths and arrays ([`table_two_prefix_selector`](Positive_Trees/TwoPrefixChoice.lean#L108)). For $`m\ge 2`$ and any finite list of programs, however, there is one such table on which no listed program computes a selector for **any** positive target length and array of distinct rows ([`no_finite_two_prefix_candidates`](Positive_Trees/TwoPrefixChoice.lean#L117)). Only the input table is available as an oracle.

### One oracle for all computable positive trees

[`universal_separate_choice`](Positive_Trees/Nonuniform.lean#L182) gives a single code $`G`$ for a sequence of pairwise distinct paths through $`S`$ with the following properties.

- For **every computable positive tree** $`T`$, some finite word $`w_T`$ prefixed to every row of $`G`$ gives a $`G`$-computable sequence of pairwise distinct paths through $`T`$.
- $`G`$ has non-PA degree and computes no perfect subtree of $`S`$. The closure of the range of every $`G`$-computable sequence of paths through $`S`$ has only finitely many accumulation points.
- For **every real** $`q<1`$, there is a uniformly computable list $`(C_i)`$ as in the path table characterization, with $`\mu([C_i])\ge q`$. The same $`G`$ solves each $`C_i`$ separately by prefixing, but computes neither a table of paths through the list nor a sequence of suitable prefix words.

**Proof.** List the computable tree codes, replacing any code that does not give a positive tree by the code of $`S`$. This uses countability, not an effective enumeration. Apply `Translations.master_preserving` once as in the [example above](#preservation-and-separation). The resulting $`G`$ cannot have PA degree, since a PA oracle computes a perfect subtree of $`S`$.

With $`G`$ fixed, take any real $`q<1`$ and apply `pa_family` with lower bound $`\max(q,1/2)`$. Each tree on the resulting list is computable and positive, so the first conclusion applies to it. A $`G`$-computable table would imply that $`G`$ has PA degree. A $`G`$-computable sequence of suitable words would give such a table by prefixing row zero.

## A sharp measure threshold

Fix $`d\ge 2`$ and let $`t_d=1-1/d`$. Write $`\mathrm{DNC}_d`$ for the class of diagonally noncomputable functions with values below $`d`$. A finite list of programs **covers** a sequence $`(T_i)`$ if for every path table $`Y`$ for the sequence, some listed program with sole oracle $`Y`$ computes a member of $`\mathrm{DNC}_d`$ ([`ComputesDNC`](Positive_Trees/DNCPrograms.lean#L12)). The program may depend on the table. No tree codes are given to the programs.

For which real numbers $`q`$ does some sequence of positive binary trees with $`\mu([T_i])\ge q`$ for all $`i`$ admit a finite covering list? In each case below, every $`q`$ strictly below the threshold is possible and no $`q`$ strictly above it is possible. For every attainable $`q`$, **one program suffices for a suitable sequence**. This does not assert that every sequence covered by a finite list is covered by a single program.

| Assumption on the sequence | Threshold | When the threshold is attained |
| --- | --- | --- |
| Uniformly computable | $`t_d=1-1/d`$ | $`d`$ is a power of two |
| Each tree computable individually | $`t_{d+1}=1-1/(d+1)`$ | $`d+1`$ is a power of two |
| Arbitrary | $`t_{d+1}`$ | $`d+1`$ is a power of two |

### Uniformly computable trees

**Binary case.** Let $`(T_i)`$ be any uniformly computable sequence of binary trees with $`\mu([T_i])>1/2`$ for **each** $`i`$. For every finite list of oracle programs, there is a single table $`Y`$, with $`Y_i\in[T_i]`$ for all $`i`$, from which none of the listed programs computes a binary diagonally noncomputable function ([`no_finite_binary_dnc_of_half_lt`](Positive_Trees/ExtractionThreshold.lean#L27)). No common positive margin above $`1/2`$ is required. For the common lower bound $`q=1/2`$, the one-bit family above has row measures $`1/2`$ or $`1`$, and one program works on every table. The measure is $`1/2`$ exactly when $`\varphi_i(i)`$ converges to $`0`$ or $`1`$.

**Finite ranges.** For any real $`q`$, there exists a uniformly computable family of positive binary trees of path measure at least $`q`$ each, covered by a finite list, **if and only if**

$$
q<t_d \quad\text{or}\quad (q=t_d \text{ and } d \text{ is a power of two}).
$$

In every affirmative case one program suffices for a suitable family ([`dnc_extraction_threshold`](Positive_Trees/ExtractionThreshold.lean#L40), [`dnc_extractor_family`](Positive_Trees/SharpExample.lean#L89)). In the other direction, no finite list covers any uniformly computable family in which every row has measure strictly above $`t_d`$. If $`d`$ is not a power of two, the weak inequality $`\mu([T_i])\ge t_d`$ already suffices for this impossibility ([`no_finite_dnc_above_threshold`](Positive_Trees/ExtractionThreshold.lean#L14)).

**Why the threshold occurs.** Suppose a finite list covers a uniformly computable sequence with all measures strictly above $`t_d`$, or at least $`t_d`$ when $`d`$ is not a power of two. On input $`e`$, consider $`n\times n`$ binary arrays specifying the first $`n`$ bits of the first $`n`$ rows. Mark an array with each output below $`d`$ witnessed by a bounded simulation of a listed program on input $`e`$ using only the specified bits. Give it all marks if a bounded search witnesses a row prefix outside its tree. These are computable finite tests. For each infinite table, either a row leaves its tree or a listed program succeeds. In both cases a finite set of bits witnesses a mark that persists at all later stages. Compactness of the space of all binary tables gives one stage $`n`$ at which every array has a mark.

Consider products $`\prod_{i<n} A_i`$ where each $`A_i`$ contains more than $`t_d 2^n`$ words of length $`n`$. Any $`d`$ such products intersect: in each row the union of the excluded sets contains fewer than $`2^n`$ words. Hence there is a mark that occurs somewhere in **every** such product. Otherwise, choosing one product missing each mark gives an intersection with no mark. Search for a stage and such a mark on input $`e`$. At an index $`e`$ of this search, the chosen mark equals $`\varphi_e(e)`$.

Now take $`A_i`$ to consist of the words $`w`$ of length $`n`$ with $`\mu([T_i]\cap[w])>0`$. Their proportion is at least $`\mu([T_i])`$. It is dyadic, so it cannot equal $`t_d`$ unless $`d`$ is a power of two. Thus this product contains an array with the chosen mark. No row prefix in the array has been rejected, so an actual program gives the forbidden answer on every extension.

In each affected row choose an extension $`v`$ of the selected word such that $`\mu([T_i]\cap[v])/\mu([v])>t_d`$. This is possible by density because the selected cylinder carries positive path measure. Pass to the trees of suffixes above these prefixes and leave the other rows unchanged. Only finitely many words need to be stored, so the new family is uniformly computable. Prepending the words converts any new table into an old one on which the identified program fails. Composing the remaining programs with this conversion gives a shorter covering list. Iteration is impossible since the product is nonempty.

**Examples below and at the bound.** For $`q<t_d`$ choose $`r,b`$ with $`b>0`$, $`2^r\le db`$ and $`1-b/2^r\ge\max(q,1/4)`$. For large $`r`$ one may take $`b=\lfloor 2^r/d\rfloor+1`$. Label the length-$`r`$ block representing $`k`$ by $`\lfloor k/b\rfloor`$. In row $`e`$ exclude the blocks labelled $`\varphi_e(e)`$ if that value is defined. The stage construction removes at most $`b`$ cylinders per row. Reading the labels computes a member of $`\mathrm{DNC}_d`$ on every table. When $`d=2^r`$, taking $`b=1`$ attains equality.

### Individually computable and arbitrary trees

Now suppose only that each $`T_i`$ is computable, with no uniform procedure required to decide membership given $`i`$ and a word. The same existence question has the answer

$$
q<t_{d+1} \quad\text{or}\quad (q=t_{d+1} \text{ and } d+1 \text{ is a power of two}).
$$

This holds both for individually computable trees ([`individual_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L34)) and with no computability assumption on the trees ([`arbitrary_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L11)). For binary output every $`q<2/3`$ is possible with one program and individually computable trees ([`individual_binary_extractor`](Positive_Trees/IndividualThreshold.lean#L50)). If every row has measure at least $`2/3`$, every finite list fails on a common table, even for arbitrary trees ([`no_finite_binary_dnc_arbitrary`](Positive_Trees/ArbitraryUpper.lean#L149)). For three outputs the bound $`3/4`$ is attainable.

**Why one more label suffices** ([`individual_extractor_family`](Positive_Trees/IndividualLower.lean#L75)). Use the block construction above with $`d+1`$ in place of $`d`$. Reserve label $`d`$ for waiting. If $`\varphi_e(e)`$ diverges, forbid label $`d`$ in row $`e`$. If it converges to $`z`$, forbid label $`z`$ if present. Each row can be computed with the excluded label fixed in advance. The choice of which label to exclude need not be computable in $`e`$.

On input $`e`$, read the label of the first block of row $`e`$. Return that label if it is below $`d`$. For label $`d`$, wait for $`\varphi_e(e)`$ to converge and return $`1`$ if its value is zero, $`0`$ otherwise. This wait always ends on a valid table and the answer differs from the diagonal whenever it is defined.

**Why a higher bound is impossible** ([`no_finite_dnc_arbitrary`](Positive_Trees/ArbitraryUpper.lean#L133)). Suppose every row has measure strictly above $`t_{d+1}`$, or at least $`t_{d+1}`$ if $`d+1`$ is not a power of two. Mark arrays only by witnessed program outputs: there is no effective test for leaving an arbitrary tree. By compactness of the product of the path sets, at some stage every array whose row cylinders all carry positive path measure has a mark. Indeed each such array extends to a path table, and a finite subcover bounds the required computations.

Call a product large if each factor contains more than $`t_{d+1}2^n`$ words of length $`n`$. The product of the positive-measure choices is large by the dyadic argument above. If each output were absent from some large product, these $`d`$ products and the product of positive-measure choices would have a common array. It would have a mark and yet miss every mark. Thus the finite search for a mark occurring in every large product terminates, without needing to decide which words carry positive measure. At its own index this search again forces one listed program to fail. Restricting the affected rows as before, now with target $`t_{d+1}`$, shortens the list. This argument uses just the finitely many chosen prefixes to convert tables; it does not require a computable presentation of the trees.

**An explicit binary example.** There is a sequence of individually computable trees, each of path measure at least $`5/8`$, for which one program works on every path table ([`individual_trees_extractor`](Positive_Trees/NonuniformFamily.lean#L133)). Divide the eight three-bit words into classes $`A,B,C`$ of sizes $`3,2,3`$. In row $`e`$ forbid $`C`$ if $`\varphi_e(e)`$ is undefined, $`A`$ if it is zero, and $`B`$ otherwise. Output $`0`$ on $`A`$ and $`1`$ on $`B`$. On $`C`$ wait for $`\varphi_e(e)`$, returning $`1`$ if it is zero and $`0`$ otherwise. The wait terminates on every valid table. Each tree is computable from its finite forbidden list, but the sequence is not uniformly computable.

### Separators at the uniform threshold

Suppose $`(T_i)`$ is uniformly computable, $`\mu([T_i])\ge t_d`$ for all $`i`$, and a finite list covers the sequence. These hypotheses are possible only for $`d`$ a power of two. Put

$$
E=\{i:\mu([T_i])=t_d\},\qquad F=\{i:\mu([T_i])=1\}.
$$

A **separator** of $`E`$ from $`F`$ is a set $`X`$ with $`E\subseteq X`$ and $`X\cap F=\varnothing`$. Write $`K=\{e:\varphi_e(e)\downarrow\}`$ for the diagonal halting set ([`halting`](Positive_Trees/Halting.lean#L12)), and $`0'`$ for its Turing degree. We identify a set of natural numbers with its characteristic function. Write $`A\le_T B`$ if $`B`$ computes $`A`$, and $`A\equiv_T B`$ if each computes the other ([`SameDegree`](Positive_Trees/EndpointDegrees.lean#L16)).

**Every separator computes the halting set** ([`Separator.separator_computes_halting`](Positive_Trees/EndpointHalting.lean#L26)). In particular,

$$
K\le_T E \qquad\text{and}\qquad F\equiv_T K.
$$

Indeed $`E`$ and $`\mathbb N\setminus F`$ are both separators ([`Separator.endpoint_computes_halting`](Positive_Trees/EndpointHalting.lean#L38), [`Separator.nonfull_computes_halting`](Positive_Trees/FullRows.lean#L26)). A row has measure less than one exactly when a word is missing from its tree. Thus $`\mathbb N\setminus F`$ is computably enumerable, so $`K`$ computes $`F`$ ([`Separator.full_rows_equiv_halting`](Positive_Trees/FullRows.lean#L43)). The characteristic functions are [`endpointRows`](Positive_Trees/EndpointPA.lean#L61) and [`Separator.fullRows`](Positive_Trees/FullRows.lean#L12).

There is a stronger statement. Call a word $`w`$ **supported** in row $`i`$ if $`\mu([T_i]\cap[w])>0`$. Let $`I`$ consist of the indices $`i`$ for which, at some length $`n`$, exactly $`t_d2^n`$ words are supported ([`Sharp.saturatedAt`](Positive_Trees/Saturation.lean#L12), [`Sharp.saturated`](Positive_Trees/Saturation.lean#L16)). At this length the supported cylinders have total measure $`t_d`$. All other cylinders meet $`[T_i]`$ in measure zero. Thus $`i\in E`$ and each supported cylinder is contained in $`[T_i]`$: a missing extension would remove a positive-measure subcylinder. This does not rule out paths in unsupported cylinders.

**Every separator of $`I`$ from $`F`$ computes $`K`$** ([`Separator.support_separator_computes_halting`](Positive_Trees/EndpointHalting.lean#L13)). In particular $`I`$ is infinite ([`Separator.saturated_infinite`](Positive_Trees/FullRows.lean#L77)), and infinitely many rows have each of the measures $`t_d`$ and $`1`$ ([`Separator.exact_and_full_infinite`](Positive_Trees/FullRows.lean#L65)). Indeed no separator can be finite or cofinite, since then it would be computable and $`K`$ is not ([`halting_not_computable`](Positive_Trees/Halting.lean#L125)).

In particular $`E`$ has PA degree ([`endpoint_rows_pa`](Positive_Trees/EndpointPA.lean#L72)), since $`K`$ computes a binary diagonally noncomputable function ([`pa_of_halting`](Positive_Trees/Halting.lean#L106)). The direct PA-degree argument already shows that infinitely many rows attain $`t_d`$ and infinitely many exceed it ([`infinite_fibers_of_pa`](Positive_Trees/PAInfinite.lean#L12), [`endpoint_rows_infinite`](Positive_Trees/EndpointPA.lean#L83)).

**Uniform weak truth-table reduction.** Write $`A\le_{\mathrm{wtt}}X`$ if some total computable $`u`$ and partial computable Boolean function $`\Phi`$ satisfy $`\Phi(j,X\upharpoonright u(j))\downarrow=A(j)`$ for every $`j`$. Here $`X\upharpoonright n`$ is the word of the first $`n`$ bits of $`X`$. Mutual reducibility is denoted by $`\equiv_{\mathrm{wtt}}`$; its equivalence classes are **weak truth-table degrees** ([`BoundedUse.wtt`](Positive_Trees/BoundedUse.lean#L15), [`BoundedUse.SameWttDegree`](Positive_Trees/BoundedUse.lean#L18)). This formulation is equivalent to bounding the oracle use by a computable function: read the bounded prefix first, or simulate the decoder using just that prefix. A weak truth-table reduction is a Turing reduction ([`BoundedUse.wtt.to_computes`](Positive_Trees/BoundedUse.lean#L97)). Compare [Nies, Definitions 1.2.19–20][nies].

For the fixed family and covering list, **one pair** $`(u,\Phi)`$ works for every separator of $`I`$ from $`F`$ ([`BoundedUse.uniformWtt`](Positive_Trees/BoundedUse.lean#L10), [`BoundedUse.uniform_support_separator`](Positive_Trees/WttSeparator.lean#L33)):

$$
\forall X\ \bigl(I\subseteq X\subseteq\mathbb N\setminus F \quad\Longrightarrow\quad
\forall j\ \Phi(j,X\upharpoonright u(j))\downarrow=K(j)\bigr).
$$

This includes all separators of $`E`$ from $`F`$ ([`BoundedUse.uniform_endpoint_separator`](Positive_Trees/WttSeparator.lean#L94)). Taking $`X=E`$ and $`X=\mathbb N\setminus F`$ gives

$$
K\le_{\mathrm{wtt}} E,\qquad F\equiv_{\mathrm{wtt}} K
$$

([`BoundedUse.endpoint_wtt`](Positive_Trees/WttSeparator.lean#L106), [`BoundedUse.full_rows_wtt`](Positive_Trees/WttDegrees.lean#L19)). Indeed complementation costs no extra queries, and nonfullness is computably enumerable, so for some computable $`g`$ we have $`F(i)=1-K(g(i))`$.

**Proof.** Induct on the length of the covering list. First suppose there is an array of supported prefixes, one of length $`n`$ in each of the first $`n`$ rows, such that some listed program fails to compute a member of $`\mathrm{DNC}_d`$ on every oracle extending the array. Fix this array independently of $`X`$. As in the [uniform proof](#uniformly-computable-trees), extend those prefixes until all affected conditional measures are strictly above $`t_d`$. Restrict the rows and remove the failing program. None of the first $`n`$ rows can now be in the new saturation set, and the other rows are unchanged. Clearing the first $`n`$ bits of any original separator therefore gives a separator for the shorter instance. On a finite input word, clear just the available bits in these positions and use the decoder given by induction, with no increase in its use bound.

Otherwise no such array exists. Use the marks from the uniform proof. On input $`e`$, first compute a stage $`n=N(e)`$ at which every array has a mark. This search uses neither $`X`$ nor the row measures.

At time $`t`$ flag a word of length $`n`$ in a row if a bounded search has found an extension outside that tree. Use increasing search bounds so that flags persist and every missing extension is eventually detected. In each of the first $`n`$ rows allow any of the following sets of length-$`n`$ words:

- a set of size strictly greater than $`t_d2^n`$;
- a set of size exactly $`t_d2^n`$, provided the row has a flag and the set contains no flagged word.

Any $`d`$ allowed products intersect. Indeed, in a given row, if one factor has size strictly above the bound, the sum of the sizes of the $`d`$ complements is strictly below $`2^n`$. Otherwise the sum is $`2^n`$ but the complements all contain a common flagged word. As $`d\ge2`$, their union again has size less than $`2^n`$. Hence some mark occurs in every allowed product: otherwise take one product missing each mark. Finite search gives a common mark $`f(e,t)`$ computably in $`e,t`$ ([`Separator.choose_mark`](Positive_Trees/SeparatorSearch.lean#L92)).

For each $`i<n`$ in $`X`$, wait for one flag in row $`i`$. The row is not full, so a missing word exists. If necessary, extend that word to length at least $`n`$. Thus the wait ends at some $`X`$-computable time $`s(e)`$. For every $`t\ge s(e)`$, the product of the supported words is allowed: a row attaining equality belongs to $`I\subseteq X`$, and none of its supported words can be flagged.

At every such time the chosen mark occurs on some array of supported words. No such word is outside its tree. Thus $`f(e,t)\ne\varphi_e(e)`$ whenever the latter is defined: equality would force one listed program to give the forbidden value throughout the corresponding cylinder of tables, contrary to the case assumption.

Uniformly in $`j`$, form an index $`p(j)`$ of the ordinary program which on input $`x`$ waits for the first stage $`t`$ witnessing convergence of $`\varphi_j(j)`$ and then returns $`f(x,t)`$. Read $`u(j)=N(p(j))`$ bits of $`X`$ and perform the preceding wait for flags. If $`\varphi_j(j)`$ halts, its first halting stage must precede $`s(p(j))`$: a later stage or equality would give the forbidden agreement at $`p(j)`$. Bounded simulation through this wait therefore decides $`K(j)`$. The same diagonal argument gives the general late-agreement lemma [`late_hit`](Positive_Trees/Halting.lean#L89).

An invalid answer string may designate a full row, making the wait diverge. This argument does not give a truth-table reduction, which would require totality on all answer strings. Nor does the initial case distinction give a uniform procedure for obtaining the reduction from indices for the family and list.

### Degrees of the exact-measure set

Fix $`d=2^r\ge2`$. Among uniformly computable families with every row of measure at least $`t_d`$ and a finite covering list, **the possible degrees of $`E`$ are exactly the degrees of $`\Pi^0_2`$ sets computing $`K`$** ([`endpoint_degree_iff`](Positive_Trees/EndpointDegrees.lean#L112)). Here $`Z`$ is $`\Pi^0_2`$ if for some computable predicate $`R`$,

$$
i\in Z \iff \forall j\,\exists s\,R(i,j,s)
$$

([`IsPi02`](Positive_Trees/DegreeDefs.lean#L11)). The classification is up to Turing equivalence. Every such degree is realized by a family covered by a single program ([`realize_endpoint_degree`](Positive_Trees/EndpointDegrees.lean#L82)).

**Necessity.** We proved $`K\le_T E`$ above. The computable fractions $`a_{i,n}=|T_i\cap 2^n|/2^n`$ decrease to $`\mu([T_i])`$. Since the latter is at least $`t_d`$,

$$
i\in E \iff \forall k\,\exists n\,\bigl(a_{i,n}<t_d+1/(k+1)\bigr).
$$

Thus $`E`$ is $`\Pi^0_2`$ ([`endpoint_rows_pi02`](Positive_Trees/EndpointComplexity.lean#L63)). This complexity bound needs neither a separator nor a covering list.

**Realization.** Take a $`\Pi^0_2`$ set $`Z`$ computing $`K`$ and a predicate $`R`$ as above. Interleave two sequences ([`assemble_rows`](Positive_Trees/EndpointJoin.lean#L52)).

- In row $`2e`$ use the block tree $`C_e^r`$. Its measure is $`t_d`$ precisely when $`\varphi_e(e)`$ converges to a value below $`d`$ ([`block_measure`](Positive_Trees/EndpointBlocks.lean#L13)). Reading the first $`r`$ bits of each even row gives one extractor for all tables ([`even_extractor`](Positive_Trees/EvenExtractor.lean#L12)).
- In row $`2i+1`$ keep every path outside $`[0^r]`$. Inside this cylinder keep the all-zero path, and for each $`j`$ retain the cylinder $`[0^{r+j}1]`$ exactly when there is no $`s`$ with $`R(i,j,s)`$. At length $`n`$, reject a word if for some $`\langle j,s\rangle<n`$ a computation of $`R(i,j,s)`$ has returned true within $`n`$ steps and $`0^{r+j}1`$ is a prefix of the word. Rejection persists under extension. This defines a uniformly computable sequence of trees ([`code_endpoint_rows`](Positive_Trees/DegreeCoding.lean#L174)).

The cylinders in the odd-row construction partition $`[0^r]`$ except for the all-zero path, which has measure zero. Thus $`2i+1\in E`$ exactly when $`i\in Z`$. This gives $`Z\le_T E`$. Conversely the set of $`e`$ with $`2e\in E`$ is computably enumerable, hence computable from $`K`$ and therefore from $`Z`$. Together with the odd rows this gives $`E\le_T Z`$.

**Weak truth-table degrees.** Under the same hypotheses on $`d`$, the possible weak truth-table degrees of $`E`$ are exactly those of $`\Pi^0_2`$ sets $`Z`$ with $`K\le_{\mathrm{wtt}}Z`$ ([`BoundedUse.endpoint_wtt_degree_iff`](Positive_Trees/WttDegrees.lean#L68)). Again one program suffices for each realization ([`BoundedUse.realize_endpoint_wtt_degree`](Positive_Trees/WttDegrees.lean#L48)). Necessity follows from the uniform reduction and the complexity bound. In the same construction, the even component is computably enumerable and hence many-one reducible to $`K`$: membership is determined by one computably selected bit of $`K`$. Thus $`Z`$ computes both components with computably bounded use, and the odd component gives $`Z`$ back directly.

### Separators of a fixed family

Keep the family and covering list fixed, and put $`M=\{i:t_d<\mu([T_i])<1\}`$. The **Turing degrees of separators of $`E`$ from $`F`$** are exactly ([`separator_degree_iff`](Positive_Trees/SeparatorDegrees.lean#L167)):

| Intermediate rows | Degrees realized by separators |
| --- | --- |
| $`M`$ finite | Only $`0'`$ |
| $`M`$ infinite | Every degree at least $`0'`$, and no others |

If $`M`$ is finite, every separator differs from $`\mathbb N\setminus F`$ on only finitely many indices. Otherwise $`M`$ is infinite and computably enumerable relative to $`K`$: $`K`$ decides $`F`$ and can search for a failed requirement in the $`\Pi^0_2`$ definition of $`E`$. Select a strictly increasing $`K`$-computable sequence $`(m_j)`$ in $`M`$. To decide if an index is in its range and recover its position, search up to the first term at least that large.

Given $`Z\ge_T K`$, put $`X(m_j)=Z(j)`$ and use $`\mathbb N\setminus F`$ elsewhere. Only intermediate rows were changed, so $`X`$ is a separator. We have $`X\le_T Z`$ by construction. Conversely, $`X`$ computes $`K`$ by the separator theorem, hence computes $`(m_j)`$ and recovers $`Z`$. This is a classification for Turing degrees, not for weak truth-table degrees.

### Exact measure and finite saturation

Write $`\deg_T A`$ for the Turing degree of $`A`$. Fix $`d`$ a power of two, $`d\ge2`$. As the uniformly computable family varies subject to the lower bound $`t_d`$ and finite coverage, the possible pairs are exactly

$$
(\deg_T E,\deg_T I)=(\deg_T P,\deg_T(P\setminus B)),
\qquad P,B\in\Pi^0_2,\quad K\le_T P,\quad K\le_T P\setminus B.
$$

Here $`P`$ and $`B`$ denote sets of natural numbers, not tree principles. The second lower bound is on the **difference**, not on $`B`$. Every pair has a realization with just one extractor ([`joint_degree_iff`](Positive_Trees/JointDegrees.lean#L73), [`realize_joint_degrees`](Positive_Trees/JointDegrees.lean#L39)).

**Necessity.** In fact $`I=E\setminus B`$ for a $`\Pi^0_2`$ set $`B`$ even without coverage ([`saturatedRows`](Positive_Trees/SaturationComplexity.lean#L14), [`saturated_rows_diff_pi02`](Positive_Trees/SaturationComplexity.lean#L68)). Test for support of a word $`w`$ by waiting until a tree level gives an upper bound strictly below $`t_d`$ for the path mass outside $`[w]`$. On a row of exact mass $`t_d`$, this happens exactly when $`w`$ is supported. Let $`i\in B`$ if for every level $`n`$ some stage certifies more than $`t_d2^n`$ words of length $`n`$. Each finite-stage test is computable, and certification persists, so this is a $`\Pi^0_2`$ condition. On $`E`$ the count of supported words is at least $`t_d2^n`$, and each level is finite. Thus $`B`$ detects precisely the failure of saturation there. Outside $`E`$ the test need not be exact. Take $`P=E`$; under coverage both $`E`$ and $`I`$ compute $`K`$ since both separate $`I`$ from $`F`$ ([`saturated_rows_compute_halting`](Positive_Trees/JointDegrees.lean#L25)).

**Realization.** Write $`d=2^{r+1}`$ with $`r\ge0`$. Use the same block trees as before on the even rows. Their exact and saturated indices coincide: when one block is excluded, exactly $`d-1`$ cylinders of length $`r+1`$ remain, all full. These rows again supply a single extractor. On odd row $`2i+1`$ proceed as follows ([`code_joint_rows`](Positive_Trees/JointCoding.lean#L83)).

1. **Exact measure.** In $`[0^{r+2}]`$ use the preceding first-one construction for $`P`$, keeping the all-zero path. The surviving mass there is zero precisely when $`i\in P`$. Initially keep every path outside this cylinder.
2. **Saturation.** Choose computable bits $`b_i(m)`$, zero at every even position, with infinitely many ones exactly when $`i\in B`$. For a presentation $`i\in B\iff\forall j\,\exists s\,R(i,j,s)`$, at stage $`t`$ let $`k_i(t)`$ be the largest $`k\le t`$ such that every $`j<k`$ has a witness $`s<t`$ verified within $`t`$ steps. Set $`b_i(2t+1)=1`$ just when $`k_i(t+1)>k_i(t)`$. This nondecreasing count is unbounded exactly on $`B`$.
3. For each $`m\ge0`$ omit the cylinder $`[0^r b_i(m)1\,0^m1]`$. The omitted cylinders are pairwise disjoint and avoid $`[0^{r+2}]`$. Their total measure is $`\sum_{m\ge0}2^{-(r+3+m)}=2^{-(r+2)}`$, independent of the bits. Hence the row has measure at least $`1-2^{-(r+1)}`$, with equality exactly on $`P`$. To test a finite word, apply the bounded first-one test and reject any word extending an omitted prefix. Only $`m`$ below the word length need be examined. Both rejections persist under extension.

Suppose $`i\in P`$. If $`i\notin B`$, take $`N`$ with $`b_i(m)=0`$ for every $`m\ge N`$. At level $`r+2+N`$ the cylinder $`[0^r01\,0^N]`$ contains only the path $`0^r01\,0^\omega`$ of the row. The reserved cylinder $`[0^{r+2}]`$ likewise contributes only one path. The earlier omissions are decided at this level, so every supported cylinder is full. Exact measure now gives saturation. If $`i\in B`$, every prefix of $`0^r01\,0^\omega`$ has both a retained and an omitted subcylinder, since both bits occur arbitrarily late. Thus at every level some supported cylinder is not full. This proves that the odd saturated indices code precisely $`P\setminus B`$.

For sets $`U,V`$ let $`U\oplus V`$ put $`U`$ on even positions and $`V`$ on odd positions. With $`E_0`$ the computably enumerable set of excluded-block indices, we obtain $`E=E_0\oplus P`$ and $`I=E_0\oplus(P\setminus B)`$. Since both odd components compute $`K`$, neither degree changes upon adjoining $`E_0`$.

**Degrees of $`I`$ alone.** These are exactly the Turing degrees of differences $`P\setminus B`$ of two $`\Pi^0_2`$ sets such that $`K\le_T P\setminus B`$ ([`saturated_degree_iff`](Positive_Trees/SaturatedDegrees.lean#L14)). To remove the requirement $`K\le_T P`$, replace $`P,B`$ by $`K\oplus P,\mathbb N\oplus B`$. The new difference is $`\varnothing\oplus(P\setminus B)`$ and has the original degree.

**A strict degree gap.** For every such $`d`$, there is a family covered by one program with

$$
\deg_T E=0',\qquad \deg_T I=0'',\qquad I\not\le_T E
$$

([`exact_first_saturated_second`](Positive_Trees/SaturatedDegrees.lean#L42)). Here $`0''`$ is the degree of $`K'`$, the halting problem relative to $`K`$. Take $`P=K\oplus\mathbb N`$ and $`B=\mathbb N\oplus\overline{K'}`$. Then $`P\setminus B=\varnothing\oplus K'`$.

For clarity, Lean uses the following presentation of the Turing jump $`X'`$ ([`oracleJump`](Positive_Trees/OracleJump.lean#L48)). An index $`e`$ belongs to $`X'`$ if for some $`n`$ the ordinary program $`e`$ returns zero on the pair consisting of $`e`$ and the code of $`X\upharpoonright n`$. This is computably enumerable in $`X`$ ([`jump_ce`](Positive_Trees/OracleJump.lean#L110)). Conversely, every domain computably enumerable in $`X`$ many-one reduces to this set: a halting oracle computation has a finite witnessing prefix, and the input can be built into its test ([`jump_complete`](Positive_Trees/OracleJump.lean#L99)). Thus this gives the usual jump degree; $`X<_T X'`$ ([`jump_computes`](Positive_Trees/OracleJump.lean#L83), [`not_computes_jump`](Positive_Trees/OracleJump.lean#L57); compare [Nies, Propositions 1.2.11–12][nies]).

Both $`K`$ and $`\overline{K'}`$ are $`\Pi^0_2`$ ([`halting_pi02`](Positive_Trees/JumpComplexity.lean#L19), [`jump_complement_pi02`](Positive_Trees/JumpComplexity.lean#L54)). For the latter, approximate $`K`$ by bounded simulation. For every prefix length, test time bound and starting stage, some approximation at or after that stage must fail to witness acceptance within that bound. This is equivalent to nonmembership because every fixed prefix eventually stabilizes.

### Computing paths from the measures

For any uniformly computable sequence of positive trees, suppose there are uniformly computable nonnegative rationals $`b_{i,k}`$ with $`\sup_k b_{i,k}=\mu([T_i])`$. Then there is a computable path table ([`computable_table_of_lower_mass`](Positive_Trees/SupportTestTable.lean#L130)). In particular this applies to uniformly computable positive measures, even without a common positive lower bound. No program using a computable table as its only oracle computes a member of $`\mathrm{DNC}_d`$ ([`no_dnc_of_computable_table`](Positive_Trees/SupportTestTable.lean#L141)): otherwise an index of the resulting computable function contradicts diagonal avoidance.

Indeed the measure of $`[T_i]`$ outside a cylinder $`[w]`$ has decreasing upper bounds from the tree levels. The cylinder carries positive path measure exactly when one such upper bound is smaller than some $`b_{i,k}`$. Starting with the empty word, search in parallel for evidence of positive measure for its two children and continue with a child for which evidence is found. Compare the single-class argument of [Cenzer and Remmel, Theorem 3.3.2][cr].

### Related results

For the half-measure construction see [Dorais et al., Theorem 4.1][ddhms]. For one application of probabilistic choice, compare [Brattka, Gherardi and Hölzl, proof of Theorem 10.1][bgh] and [Brattka, Hendtlass and Kreuzer, Lemma 7.12][bhk-threshold]. The latter treats the problem of choosing one of $`d`$ values when at most one is excluded; [their Theorem 5.2][bhk-parallel] relates countably many such choices to bounded diagonal noncomputability. See also [Higuchi and Kihara, Proposition 79][hk-parallel]. A nonreduction for one application does not by itself rule out a reduction using countably many applications.

For finite colorings and compactness on a fixed alphabet, compare [Cenzer and Hinman, Proposition 2.9 and the proof of Theorem 2.10][ch]. [Kihara, Proposition 4.2][kihara] uses an extra waiting label for finite choice with hidden exclusions. His Proposition 4.4 gives a related nonreduction for a larger alphabet, and Theorem 4.7 compares different alphabet sizes and numbers of exclusions. The arguments above also have to handle a countable product of closed path sets, a finite list of programs and the distinction between strict and weak measure bounds.

For the elimination of a finite list on a closed class, compare [Greenberg, Miller and Nies, Lemma 2.6 in the preprint][gmn]. Here the argument uses positive-measure cylinders so that restriction preserves the required row bounds after further extension.

For the complexity of measure comparisons without the covering hypothesis, see [Cenzer and Remmel, Theorem 9.5.1][cr-index], which attributes the result to [their work on index sets in computable analysis][cr-analysis]. For a fixed computable $`0<q<1`$, the index sets for effectively closed classes of measure $`<q`$ and $`\le q`$ are respectively $`\Sigma^0_1`$-complete and $`\Pi^0_2`$-complete. Here the lower bound turns the second comparison into equality. The degree classification also requires a reduction from $`K`$ for **every** covered family and a realization that preserves coverage.

[Cholak, Downey, Greenberg and Turetsky][cdgt] study degrees in separating classes for disjoint computably enumerable sets. Here $`F`$ is co-computably enumerable and has degree $`0'`$, so it cannot also be computably enumerable.

For a computably enumerable set $`Y`$, Arslanov’s completeness criterion in its weak truth-table form says that $`K\le_{\mathrm{wtt}}Y`$ if and only if some diagonally noncomputable function is weak truth-table reducible to $`Y`$ [Nies, Theorem 4.1.11(ii)][nies-dnc]. For the Turing version in terms of fixed points see [Terwijn, Theorem 4.1][terwijn]. In the separator theorem the covering programs act on path tables, not on separators. The separator need not be computably enumerable, and a single reduction works for all separators of $`I`$ from $`F`$ for each fixed covered family.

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
- **[Cenzer and Hinman][ch].** Douglas Cenzer and Peter G. Hinman, [*Degrees of difficulty of generalized r.e. separating classes*](https://doi.org/10.1007/s00153-007-0058-y), *Archive for Mathematical Logic* **46** (2008), 629–647. Proposition 2.9 and the proof of Theorem 2.10 in the authors’ version.
- **[Cenzer and Remmel][cr].** Douglas Cenzer and Jeffrey B. Remmel, *Effectively Closed Sets: $`\Pi^0_1`$ Classes*, May 2017 draft, Theorem 3.3.2.
- **[Cenzer and Remmel][cr-analysis].** Douglas Cenzer and Jeffrey B. Remmel, *Index sets in computable analysis*, *Theoretical Computer Science* **219** (1999), 111–150. For the measure comparisons see [Theorem 9.5.1 of the 2017 draft][cr-index].
- **[Cholak et al.][cdgt].** Peter Cholak, Rod Downey, Noam Greenberg and Daniel Turetsky, [*Realizing computably enumerable degrees in separating classes*](https://doi.org/10.1142/9789819806584_0002), in *Higher Recursion Theory and Set Theory*, Lecture Notes Series, Institute for Mathematical Sciences, National University of Singapore **44** (2025), 19–35. See the definition on p. 2 of [arXiv:2008.10127v1](https://arxiv.org/abs/2008.10127v1).
- **[Chong et al.][clwy].** C. T. Chong, Wei Li, Wei Wang and Yue Yang, [*On the computability of perfect subsets of sets with positive measure*](https://doi.org/10.1090/proc/14413), *Proceedings of the American Mathematical Society* **147** (2019), 4021–4028. See [arXiv:1808.06082v2](https://arxiv.org/abs/1808.06082v2), §§2–4.
- **[Dorais et al.][ddhms].** François G. Dorais, Damir D. Dzhafarov, Jeffry L. Hirst, Joseph R. Mileti and Paul Shafer, [*On uniform relationships between combinatorial problems*](https://doi.org/10.1090/tran/6465), *Transactions of the American Mathematical Society* **368** (2016), 1321–1359. Theorem 4.1 and Proposition 4.5 in [arXiv:1212.0157v5](https://arxiv.org/abs/1212.0157v5).
- **[Greenberg, Miller and Nies][gmn].** Noam Greenberg, Joseph S. Miller and André Nies, [*Highness properties close to PA completeness*](https://doi.org/10.1007/s11856-021-2200-7), *Israel Journal of Mathematics* **244** (2021), 419–465. Lemma 2.6 in [arXiv:1912.03016v1](https://arxiv.org/abs/1912.03016v1), Lemma 2.7 in the [authors’ later version](https://people.math.wisc.edu/~jsmiller8/Papers/NearPA.pdf#page=12).
- **[Higuchi and Kihara][hk].** Kojiro Higuchi and Takayuki Kihara, [*Inside the Muchnik degrees II: The degree structures induced by the arithmetical hierarchy of countably continuous functions*](https://doi.org/10.1016/j.apal.2014.03.001), *Annals of Pure and Applied Logic* **165** (2014), 1201–1241. Corollary 70 and Proposition 79 in [arXiv:1309.1937v1](https://arxiv.org/abs/1309.1937v1).
- **[Hirschfeldt, Jockusch and Schupp][hjs].** Denis R. Hirschfeldt, Carl G. Jockusch Jr. and Paul E. Schupp, [*Coarse computability, the density metric, Hausdorff distances between Turing degrees, perfect trees, and reverse mathematics*](https://doi.org/10.1142/S0219061323500058), *Journal of Mathematical Logic* **24** (2024), 2350005. Theorem 7.18 in [arXiv:2106.13118v1](https://arxiv.org/abs/2106.13118v1).
- **[Jockusch][jockusch].** Carl G. Jockusch Jr., *Degrees of functions with no fixed points*, in *Logic, Methodology and Philosophy of Science VIII*, Studies in Logic and the Foundations of Mathematics **126** (1989), 191–201. See also [Dorais, Hirst and Shafer, introduction](https://arxiv.org/pdf/1401.3823v2#page=1).
- **[Khan and Miller][km].** Mushfeq Khan and Joseph S. Miller, [*Forcing with bushy trees*](https://doi.org/10.1017/bsl.2017.12), *The Bulletin of Symbolic Logic* **23** (2017), 160–180. Theorem 3.2 in [arXiv:1503.08870v2](https://arxiv.org/abs/1503.08870v2).
- **[Kihara][kihara].** Takayuki Kihara, [*Lawvere-Tierney topologies for computability theorists*](https://doi.org/10.1090/btran/134), *Transactions of the American Mathematical Society, Series B* **10** (2023), 48–85. Propositions 4.2 and 4.4 and Theorem 4.7 in [arXiv:2106.03061v1](https://arxiv.org/abs/2106.03061v1).
- **[Nies][nies].** André Nies, [*Computability and Randomness*](https://doi.org/10.1093/acprof:oso/9780199230761.001.0001), Oxford Logic Guides **51**, Oxford University Press, 2009. See [§1.2][nies] and [Theorem 4.1.11(ii)][nies-dnc].
- **[Pauly and Fouché][pf-choice].** Arno Pauly and Willem L. Fouché, [*How constructive is constructing measures?*](https://doi.org/10.4115/jla.2017.9.c3), *Journal of Logic & Analysis* **9**:c3 (2017), 1–30. Theorem 39, Proposition 40 and Corollary 47 in the published version.
- **[Terwijn][terwijn].** Sebastiaan A. Terwijn, [*Generalizations of the recursion theorem*](https://doi.org/10.1017/jsl.2018.52), *The Journal of Symbolic Logic* **83** (2018), 1683–1690. Theorem 4.1 in [arXiv:1803.10843v1](https://arxiv.org/abs/1803.10843v1).
- **[Anglès d’Auriac et al.][ideal].** Paul-Elliot Anglès d’Auriac, Peter A. Cholak, Damir D. Dzhafarov, Benoît Monin and Ludovic Patey, [*Milliken’s tree theorem and its applications: a computability-theoretic perspective*](https://doi.org/10.1090/memo/1457), *Memoirs of the American Mathematical Society* **293** (2024), no. 1457. Lemma 2.10(1) in [arXiv:2007.09739v2](https://arxiv.org/abs/2007.09739v2).

[nies]: https://doi.org/10.1093/acprof:oso/9780199230761.003.0001
[nies-dnc]: https://doi.org/10.1093/acprof:oso/9780199230761.003.0004
[cr-index]: https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=270
[cr-analysis]: https://doi.org/10.1016/S0304-3975(98)00286-2
[cdgt]: https://arxiv.org/pdf/2008.10127v1#page=2
[terwijn]: https://arxiv.org/pdf/1803.10843v1#page=4
[ch]: https://people.clas.ufl.edu/cenzer/files/n79.pdf#page=9
[cr]: https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=117
[kihara]: https://arxiv.org/pdf/2106.03061v1#page=15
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
