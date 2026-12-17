# Paths and perfect subtrees of positive binary trees

These Lean 4 proofs construct a countable Turing ideal satisfying $`\mathsf{P}^-\land\neg\mathsf{P}`$ and prove that the finite cut analogues of both principles are equivalent to weak König’s lemma over $`\mathsf{RCA}_0`$.

The results concern the following questions posed by Wei Wang in the [Tianyuan 2025 problem collection, §5 (arXiv version)][wang]:

- **Whether $`\mathsf{P}^-\Rightarrow\mathsf{P}`$ holds over $`\mathsf{RCA}_0`$.** The [model construction](RESULTS.md#preservation-and-separation) gives a negative answer to [Problem 10][wang]. Every positive binary tree coded in the model has a coded sequence of pairwise distinct paths, but one computable tree containing at least three quarters of each level has no perfect subtree coded in the model.
- **How the implications change when dimension replaces measure.** For the [finite cut formulation of positive Hausdorff dimension](#finite-cuts), the analogues of $`\mathsf{P}^-`$, $`\mathsf{P}`$, $`\mathsf{P}^+`$ and $`\mathsf{WWKL}`$ are each equivalent to $`\mathsf{WKL}`$ in every model of $`\mathsf{RCA}_0`$, including nonstandard models. [Problem 11][wang] does not specify a notion of dimension.

A paper presenting these results and their proofs is in preparation.

[Main results](#main-results-in-lean) · [Constructions and proof sketches](RESULTS.md) · [Separator degrees](DEGREES.md) · [Verification](#build-and-verify)

## Notation and principles

We index bits from zero. A real is an infinite binary sequence. Write $`2^n`$ for the words of length $`n`$, or their number in numerical expressions. Two words are incompatible if neither extends the other. Write $`\mu`$ for fair-coin measure. Numerical bounds are real unless specified otherwise.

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

Over $`\mathsf{RCA}_0`$, the base theory with $`\Sigma^0_1`$ induction and $`\Delta^0_1`$ comprehension (allowing set parameters), the following implications hold [by Barmpalias–Wang, §1.2][bw]:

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

In a principle interpreted in $`J`$, both the input tree and the output must have codes in $`J`$ (`Domain.fromCodes`). A tree code decides membership of finite words. A sequence code $`G`$ gives all the bits $`X_i(r)=G(\langle i,r\rangle)`$ using `Nat.pair`. Having each $`X_i`$ separately in $`J`$ does not by itself supply such a code in $`J`$. Statements about individual trees and their path sets use ordinary Cantor space unless a model or ideal is specified. Lean names omit the common namespace.

A list $`(T_i)`$ is **uniformly computable** if one algorithm decides $`\sigma\in T_i`$ given $`i,\sigma`$. A **path table** is one real coding a path through each $`T_i`$; paths in different rows need not be distinct.

Fix an enumeration $`(\varphi_e)`$ of the partial computable functions on the natural numbers. For $`m\ge1`$, the block tree $`C_e^m`$ admits all words of length less than $`m`$. At length $`n\ge m`$ it rejects a word exactly when the stage-$`n`$ approximation to $`\varphi_e(e)`$ returns the integer represented by the first $`m`$ bits, most significant bit first. Thus at most one length-$`m`$ cylinder is excluded from the path set.

### Positive measure

| Statement | Lean theorem |
| --- | --- |
| **Separation.** There is a countable Turing ideal $`J`$ satisfying $`\mathsf{P}^-\land\neg\mathsf{P}`$. | [`exists_pminus_not_pplain`](Positive_Trees/Separation.lean#L56) |
| **Counterexample.** The tree $`S`$ coded by `Small.code` is computable and $`4\lvert S\cap 2^n\rvert\ge 3\cdot 2^n`$ for every $`n`$. Its code is in $`J`$, but no code for a perfect subtree of $`S`$ is in $`J`$. | [`exists_pminus_witness`](Positive_Trees/Separation.lean#L43) |
| $`\mathsf{P}\Rightarrow\mathsf{P}^-`$ in every Turing ideal. The membership code of a perfect tree computes a sequence of distinct paths. | [`PPlain.minus`](Positive_Trees/Extraction.lean#L139), `Search.pathTable_computes` |
| **Countably many trees.** Given a positive tree $`W`$ and countably many positive trees $`T_i`$, there is a sequence of distinct paths through $`W`$ that computes such a sequence for each $`T_i`$, with a separate reduction for each $`i`$. | [`Translations.master`](Positive_Trees/Requests.lean#L34) |
| **[Nonuniformity](RESULTS.md#why-the-reductions-cannot-be-uniform).** There is a uniformly computable list of trees, each of measure at least $`1/2`$, such that any oracle computing a single table of paths computes a perfect subtree $`R\subseteq S`$ with $`\mu([R])\ge 1/4`$. | [`table_preserves_measure`](Positive_Trees/Nonuniform.lean#L66) with $`k=1`$ |
| **[PA degrees](RESULTS.md#pa-degrees-and-uniform-path-tables).** An oracle has PA degree if it computes a path through every infinite computable binary tree. For each real $`q<1`$, some uniformly computable list of trees of measure at least $`q`$ admits a single oracle-computable table of paths exactly for oracles of PA degree. | [`pa_family`](Positive_Trees/PADegree.lean#L15) |
| **[Two prescribed prefixes](RESULTS.md#two-prescribed-prefixes).** For each index $`e`$, some bit $`b`$ works for every $`m\ge1`$: prepending $`0^{m-1}b`$ to every member of any sequence of distinct reals gives distinct paths through the block tree $`C_e^m`$. An oracle computes such a selector $`e\mapsto b`$ exactly when it has PA degree. | [`two_prefix_choice`](Positive_Trees/TwoPrefixChoice.lean#L85), [`pa_iff_two_prefix_selector`](Positive_Trees/TwoPrefixChoice.lean#L96) |
| **[One oracle for all computable positive trees](RESULTS.md#one-oracle-for-all-computable-positive-trees).** A single non-PA oracle $`G`$ computes a sequence of distinct paths through each such tree separately but computes no perfect subtree of $`S`$. The closure of the range of every $`G`$-computable sequence of paths through $`S`$ has only finitely many accumulation points. For every $`q<1`$ some uniformly computable list of trees of measure at least $`q`$ has no $`G`$-computable path table. | [`universal_separate_choice`](Positive_Trees/Nonuniform.lean#L182) |

The same ideal also fails $`\mathsf{P}^+`$, $`\mathsf{WKL}`$ and the one-path principle for the [finite cut condition](#finite-cuts) ([`joint_ideal`](Positive_Trees/Consequences.lean#L17)). Indeed, each of these principles implies $`\mathsf{P}`$ in every Turing ideal (`IsIdeal.not_plain_consequences`).

Lean proves the [chain above](#known-results-and-open-questions) in arbitrary base models ([`RCA.measure_chain`](Positive_Trees/Consequences.lean#L220)). In Turing ideals the argument also has a computational form. Weak König’s lemma supplies a positive perfect subtree (`Domain.WKL.measure`, `Domain.flowMaps_of_ideal`, `Domain.fromCodes_plus`). Forgetting positivity gives $`\mathsf{P}^+\Rightarrow\mathsf{P}`$ (`PPlus.forget`). Reading row zero gives $`\mathsf{P}^-\Rightarrow\mathsf{WWKL}`$ (`PMinus.one`).

**Why preservation matters.** In the ideal of computable sets, $`\mathsf{P}^-`$ and $`\mathsf{P}`$ both fail (`computable_failure`). A separating ideal must contain a sequence code for every positive tree coded in it, yet omit every code of a perfect subtree of one fixed positive tree. The [preservation theorem](RESULTS.md#preservation-and-separation) allows the ideal to grow one sequence at a time.

[More generally](RESULTS.md#preservation-and-separation), after $`d`$ successive choices of sequences by the preservation theorem, the $`d`$th iterated set of accumulation points of the closure of any computable sequence through $`S`$ relative to the resulting join is finite. This also holds relative to the join with almost every additional fair real (`Packet.simultaneous_restrictions`).

**[Trees of random paths](RESULTS.md#scheduled-arrays-and-randomness).** Fix an optimal prefix-free machine $`U`$. The deficiency of a word $`\sigma`$ is $`|\sigma|-K_U(\sigma)`$, where $`K_U(\sigma)`$ is the length of a shortest program for $`\sigma`$. Lean uses the complexity characterization of Martin-Löf randomness: a path $`X`$ is random if and only if there is a constant $`c_X`$ such that $`K_U(X\upharpoonright n)\ge n-c_X`$ for every $`n`$ ([`Deficiency.PathRandom`](Positive_Trees/ProperProtection.lean#L19)). By contrast, **uniformly bounded deficiency** requires one upper bound on the deficiencies of all nodes of a tree.

A tree is **pruned** if every node lies on a path through the tree ([`Pruned`](Positive_Trees/Proper.lean#L13)). For a coded binary tree, the equivalent condition used over $`\mathsf{RCA}_0`$ is that every node has a child in the tree ([`RCA.Pruned`](Positive_Trees/RCAPreservation.lean#L16)). From any node, repeatedly taking the left child if available and the right child otherwise gives a path coded in the model.

There is a pruned tree of uniformly bounded deficiency whose path set has exactly one accumulation point and whose level widths have a primitive recursive lower bound tending to infinity. It computes no perfect tree all of whose paths are Martin-Löf random. Every pruned tree of uniformly bounded deficiency that it computes has only finitely many accumulation points in its path set. Both restrictions persist after adjoining almost every real in fair-coin measure ([`Deficiency.exists_protected`](Positive_Trees/ProperEndpoint.lean#L24), [`Deficiency.exists_optimal_protected`](Positive_Trees/ProperEndpoint.lean#L30)).

In a partial answer to their question (c), [Barmpalias and Zhang, Theorem 1.2][bz] construct a pruned tree of uniformly bounded deficiency whose level widths have an unbounded computable lower bound. No computation from this tree with computably bounded oracle use produces a perfect tree all of whose paths are Martin-Löf random. [Barmpalias–Wang, Theorem 1.2 of the superseded preprint][bw-growth] already stated this noncomputation result without the use bound. We make no priority claim for that assertion.

**A second witness to the separation.** A real is a path through the [computable tree](RESULTS.md#scheduled-arrays-and-randomness) $`T_2`$ exactly when all its prefixes have deficiency at most two. The tree contains at least three quarters of every level, so $`\mu([T_2])\ge 3/4`$. There is a countable Turing ideal satisfying $`\mathsf{P}^-`$ that contains a code for $`T_2`$ but no code for a perfect subtree of $`T_2`$. Thus $`\mathsf{P}`$ fails in this ideal ([`Deficiency.separation`](Positive_Trees/ProperEndpoint.lean#L38)).

### Finite cuts

A cut at height $`N`$ is a finite prefix-free set $`C`$ of nodes of $`T`$ of length at most $`N`$ such that every node at height $`N`$ extends some member of $`C`$. For $`s\in\mathbb Q`$ with $`0<s\le 1`$ and $`k\in\mathbb N`$, write $`B_{s,k}(T)`$ if at **every** height and for **every** such cut,

$$
\sum_{\sigma\in C} 2^{-\lceil s|\sigma|\rceil} \ \ge\ 2^{-k}.
$$

Here $`|\sigma|`$ is the length of $`\sigma`$. At $`s=1`$, existence of such a $`k`$ is equivalent to positive measure (`positive_iff_bound`). The condition `DimPos` means that $`B_{s,k}(T)`$ holds for some such $`s,k`$. We use this finite cut condition for the dimension analogue in [Problem 11][wang]. In ordinary Cantor space, `DimPos` holds exactly when $`\dim_H([T])>0`$ ([`dimPos_iff_dimH_pos`](Positive_Trees/MetricCuts.lean#L231)). Compactness reduces cylinder covers to finite covers, and rounding changes each weight by at most a factor of two. We do not identify it with a definition using arbitrary metric covers inside the model.

In a model $`(M,\mathcal S)`$, $`M`$ is the number domain and $`\mathcal S`$ the family of available sets of numbers. Write $`s=a/b`$ with $`1\le a\le b`$. All number parameters, heights and sequence indices range over $`M`$. Trees, paths and sequences have codes in $`\mathcal S`$. At each height, two sets in $`\mathcal S`$ record the visited nodes and the stopping nodes of a cut, respectively. A number in $`M`$ codes the table of cut costs. Lean proves the equivalences for [`RCA.ModelsRCA0`](Positive_Trees/RCASchemes.lean#L53), using [`RCA.PositiveDimension`](Positive_Trees/RCAClassification.lean#L31) for the internal cut condition. The [proof notes](RESULTS.md#finite-cuts-over-the-base-theory) explain the coding functions and the metatheory outside Lean.

| Statement | Lean theorem |
| --- | --- |
| Replace “positive” throughout $`\mathsf{P}^-`$, $`\mathsf{P}`$, $`\mathsf{P}^+`$ and $`\mathsf{WWKL}`$ by “satisfies the finite cut condition”, including for the output of $`\mathsf{P}^+`$. In every such model, **each resulting principle is equivalent to $`\mathsf{WKL}`$**. | [`RCA.classification`](Positive_Trees/RCAClassification.lean#L108), [`Domain.ideal_classification`](Positive_Trees/Ideal.lean#L43) |
| In every such model, $`\mathsf{WKL}`$ is equivalent to the following statement: for every binary tree $`T`$ and all admissible $`s,k`$, if $`B_{s,k}(T)`$, then some perfect subtree $`R`$ of $`T`$ satisfies $`B_{s,k+1}(R)`$. | [`RCA.preserve_bound_iff`](Positive_Trees/RCAClassification.lean#L120), [`Flow.positive_perfect`](Positive_Trees/Flow.lean#L392), [`Domain.ideal_preserve_bound_iff`](Positive_Trees/Ideal.lean#L52) |
| In every such model, each of the sequence and two perfect subtree principles for `DimPos` implies all three measure principles $`\mathsf{P}^-`$, $`\mathsf{P}`$ and $`\mathsf{P}^+`$. | [`RCA.dimension_implies_measure`](Positive_Trees/Consequences.lean#L244), [`Domain.ideal_comparison`](Positive_Trees/Ideal.lean#L67) |

The first row requires only *some* bound for the output in the analogue of $`\mathsf{P}^+`$. The second keeps the same exponent and at least half the original lower bound. None of the nine implications in the third row reverses: the $`\omega`$-model of $`\mathsf{P}^+\land\neg\mathsf{WKL}`$ from [Barmpalias–Wang, Theorem 1.9(c)][bw] satisfies all three measure principles and none of the three finite-cut principles. Lean checks this deduction ([`comparison_if_countermodel`](Positive_Trees/Consequences.lean#L33)); the model’s existence is external.

See [the base-theory argument](RESULTS.md#finite-cuts-over-the-base-theory) and [the Turing-ideal proof and comparison with Hausdorff content](RESULTS.md#finite-cuts-and-flows).

**A uniform bound from first bits.** For each computable $`T`$ satisfying $`B_{s,k}(T)`$, there is a uniformly computable list of trees of measure at least $`1/2`$ such that any oracle computing just the sequence of first bits of paths through them computes a perfect subtree $`R\subseteq T`$ satisfying $`B_{s,k+1}(R)`$ ([`first_bits_preserve_bound`](Positive_Trees/Nonuniform.lean#L49)).

**[How much of the bound can be preserved?](RESULTS.md#fractional-and-exact-preservation)** Keep the exponent $`s`$ fixed when passing to a perfect subtree. The distinction between a fractional and an exact lower bound changes the strength of the principle over $`\mathsf{RCA}_0`$.

| Required lower bound on all cuts of the output | Strength | Lean theorem |
| --- | --- | --- |
| $`q\,2^{-k}`$, for any fixed rational $`0<q<1`$, with $`s,k`$ varying | $`\mathsf{WKL}_0`$ | [`RCA.fraction_at_iff`](Positive_Trees/RCASlack.lean#L85) |
| $`2^{-k}`$, for all $`s,k`$ | $`\mathsf{ACA}_0`$ | [`RCA.exact_preservation_iff`](Positive_Trees/RCAThreshold.lean#L26) |
| $`2^{-k}`$, even for a fixed $`(s,k)\ne(1,0)`$ and pruned input | $`\mathsf{ACA}_0`$ | [`RCA.exact_at_iff`](Positive_Trees/RCAThreshold.lean#L16) |

Here $`\mathsf{ACA}_0`$ adds comprehension for all arithmetical formulas (number quantifiers and set parameters, but no set quantifiers). For $`s=1,\ k=0`$ the input must be the full tree ([`RCA.full_of_cutTest`](Positive_Trees/RCAExactFull.lean#L105)), so one may take the tree itself ([`RCA.exact_full`](Positive_Trees/RCAExactFull.lean#L112)). At $`s=1,\ k=1`$ even restricting to pruned inputs with exactly $`2^{n-1}+n`$ nodes at each level $`n\ge1`$ gives the same reversal ([`RCA.half_width_iff`](Positive_Trees/RCAThreshold.lean#L33)).

For $`s<1`$ the fractional equivalence holds even for each fixed $`s,k`$ on unrestricted inputs ([`RCA.fixed_fraction_iff`](Positive_Trees/RCAReverseFraction.lean#L243)). The subtree may depend on $`q`$. Requiring one subtree to work for every rational $`0<q<1`$ coded in the model is exactly preservation of the full bound ([`RCA.cutTest_iff_all_fractions`](Positive_Trees/RCASlack.lean#L99)).

### Simultaneous choices of dense cylinders

A word $`\sigma`$ is good for $`T`$ at error $`\delta`$ if for every $`m\ge0`$ at least $`(1-\delta)2^m`$ of its extensions by $`m`$ bits belong to $`T`$. In every model of $`\mathsf{RCA}_0`$, each positive tree has a good word at each rational error $`0<\delta<1`$ ([`RCA.Density.individual`](Positive_Trees/RCADensityIndividual.lean#L112)).

Over $`\mathsf{RCA}_0`$, each of the following [simultaneous choice principles](RESULTS.md#simultaneous-choices-of-cylinders) is equivalent to $`\mathsf{ACA}_0`$.

1. For every positive tree $`T`$ there is a coded sequence of words $`(\sigma_i)`$ such that each $`\sigma_i`$ is good for $`T`$ at error $`2^{-(i+3)}`$.
2. For every positive tree $`T`$ there is a coded sequence of finite lists of words $`(C_i)`$ such that each $`C_i`$ contains at least one word good for $`T`$ at error $`2^{-(i+3)}`$. No common bound on the list lengths is required.

Each principle remains equivalent to $`\mathsf{ACA}_0`$ when restricted to trees that contain at least three quarters of every level and include every word with a one at each even position ([`RCA.Density.classification`](Positive_Trees/RCADensity.lean#L75)).

### Path tables and separator degrees

Fix $`d\ge2`$ and write $`t_d=1-1/d`$. A function $`f:\mathbb N\to\{0,\ldots,d-1\}`$ is **diagonally noncomputable** if $`f(e)\ne\varphi_e(e)`$ whenever the latter is defined, for the fixed enumeration of partial computable functions. Here a row is one tree in the family. A finite list of programs **covers** a family if, for every path table, some listed program computes such a function from that table alone. The program may depend on the table.

| Family of positive binary trees | Supremum of common measure bounds allowing finite coverage | Attainment |
| --- | --- | --- |
| [Uniformly computable](RESULTS.md#uniformly-computable-trees) | $`t_d`$ | Exactly when $`d`$ is a power of two. [`dnc_extraction_threshold`](Positive_Trees/ExtractionThreshold.lean#L40) |
| [Individually computable or arbitrary](RESULTS.md#individually-computable-and-arbitrary-trees) | $`t_{d+1}`$ | Exactly when $`d+1`$ is a power of two. [`individual_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L34), [`arbitrary_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L11) |

For each attainable bound one program suffices for a suitable family. At $`d=2`$, even if every row of a uniformly computable family has measure strictly greater than $`1/2`$ with no common margin, no finite list covers it ([`no_finite_binary_dnc_of_half_lt`](Positive_Trees/ExtractionThreshold.lean#L27)).

Now fix a **uniformly computable** family covered by a finite list, with every row of measure at least $`t_d`$. Write $`E`$ for indices of measure exactly $`t_d`$, $`F`$ for those of measure one, and $`N=\mathbb N\setminus F`$. A row is **finitely saturated** if at some length $`n`$ exactly $`t_d2^n`$ cylinders meet its path set in positive measure. The index set of finitely saturated rows $`I`$ satisfies $`I\subseteq E\subseteq N`$. A separator of $`L`$ from $`F`$ is a set $`L\subseteq X\subseteq N`$.

Write $`K`$ for the halting set and $`0',0''`$ for the Turing degrees of $`K`$ and its jump. A weak truth-table reduction is a Turing reduction with computably bounded oracle use. The **spectrum** of a collection of sets is the set of their degrees for the specified reducibility.

| Result | Lean theorem |
| --- | --- |
| **[Uniform reduction](DEGREES.md#separators-at-the-uniform-threshold).** One weak truth-table reduction computes $`K`$ from every separator of $`I`$ from $`F`$, hence also from every separator of $`E`$ from $`F`$. | [`BoundedUse.uniform_support_separator`](Positive_Trees/WttSeparator.lean#L33), [`BoundedUse.uniform_endpoint_separator`](Positive_Trees/WttSeparator.lean#L94) |
| **[Exact rows](DEGREES.md#separators-of-a-fixed-family).** Separators of $`E`$ from $`F`$ realize only $`0'`$ when $`N\setminus E`$ is finite, and exactly the Turing degrees at least $`0'`$ otherwise. | [`separator_degree_iff`](Positive_Trees/SeparatorDegrees.lean#L167) |
| **[Saturated rows](DEGREES.md#spectra-of-saturated-row-separators).** When $`N\setminus I`$ is infinite, the Turing spectrum of separators of $`I`$ from $`F`$ contains $`0'`$ and all degrees at least $`0''`$. For every $`d=2^r\ge2`$ [this minimum](DEGREES.md#the-least-spectrum-with-infinitely-many-free-positions) is attained. | [`infinite_free_spectrum`](Positive_Trees/InfiniteProfile.lean#L236), [`Flexible.second_jump_gap`](Positive_Trees/Gap.lean#L114) |
| **[Bounded use](DEGREES.md#when-bounded-use-suffices).** For $`I\subseteq L\subseteq N`$, separators of $`L`$ from $`F`$ realize every weak truth-table degree above or equal to that of $`K`$ exactly when $`N\setminus L`$ contains an infinite $`W\le_{\mathrm{wtt}}K`$ whose increasing enumeration is computably bounded. | [`BoundedUse.separator_cone_iff`](Positive_Trees/SeparatorCone.lean#L46), [`BoundedUse.turing_not_wtt_cone`](Positive_Trees/SeparatorCone.lean#L63) |

For separators of $`E`$ from $`F`$, infinitely many intermediate rows ($`t_d<\mu([T_i])<1`$) suffice for the full Turing cone above $`K`$ but [need not suffice](DEGREES.md#when-bounded-use-suffices) for the full weak truth-table cone.

**[What separators can compute](DEGREES.md#which-reals-can-separators-compute).** For arbitrary sets $`L\subseteq N\subseteq\mathbb N`$, consider all reals weak truth-table computable from some $`X`$ with $`L\subseteq X\subseteq N`$. If $`N\setminus L`$ contains an infinite subset with computably bounded increasing enumeration, one total truth-table procedure maps these separators onto Cantor space. Otherwise the outputs form a null, meagre set of Hausdorff dimension zero in the usual Cantor metric ([`BoundedUse.wttOutputs_dichotomy`](Positive_Trees/OutputDichotomy.lean#L27), [`BoundedUse.wttOutputs_dimH_zero`](Positive_Trees/OutputDimension.lean#L80)). The latter case occurs even when exact/full separators realize every Turing degree at or above $`0'`$ and no others ([`BoundedUse.sparse_example`](Positive_Trees/Consequences.lean#L94)).

**[Varying the family](DEGREES.md#exact-measure-and-finite-saturation).** For $`d=2^r\ge2`$, the possible degree pairs of $`E,I`$ are precisely the degrees of $`P,P\setminus B`$ for $`\Pi^0_2`$ sets $`P,B`$ where both $`P`$ and $`P\setminus B`$ compute $`K`$. A set is $`\Pi^0_2`$ if membership has the form $`\forall n\,\exists s\,R(i,n,s)`$ for a computable predicate $`R`$. This classification holds for Turing and weak truth-table reducibility separately, using the same reducibility throughout ([`joint_degree_iff`](Positive_Trees/JointDegrees.lean#L73), [`BoundedUse.joint_wtt_degree_iff`](Positive_Trees/WttJoint.lean#L67)). The Turing degree pairs $`(0',0'')`$ and $`(0'',0')`$ each occur with one program ([`exact_first_saturated_second`](Positive_Trees/SaturatedDegrees.lean#L42), [`Independence.exact_second_saturated_first`](Positive_Trees/Independence.lean#L84)).

### Compact advice and LT reducibility

In $`\mathrm{Error}_{1/k}`$, one of $`k`$ labels is secretly forbidden and the output must be a different label. In [Kihara’s compact-advice formulation][kihara-prob] of $`\mathrm{ProbError}_{\varepsilon}`$, the public input is an oracle program and an input to it. The private input is a compact subset of Cantor space of measure at least $`1-\varepsilon`$ on which the program halts. Any output obtained on this set is a legal answer. An **evaluator** assigns to each program, input and oracle a possibly undefined natural-number output ([`CompactGame.Eval`](Positive_Trees/CompactGame.lean#L12)). A [bilayered Turing (LT) reduction][kihara-game] uses a partial computable strategy that sees only the public input and the replies to its queries. A helper who sees the private input and the whole history supplies the private part of each query. The helper need not be computable. The public strategy may adapt its queries but must terminate correctly on every legal play.

Fix $`0<\varepsilon<1`$. Let $`r`$ be the least integer $`j\ge2`$ such that $`j\varepsilon>1`$, also allowing equality if $`j`$ is a power of two. For every $`k\ge2`$,

$$
\begin{aligned}
\mathrm{Error}_{1/k}\leq_{\mathrm{LT}}\mathrm{ProbError}_{\varepsilon}
   &\iff k\ge r,\\
\mathrm{ProbError}_{\varepsilon}\leq_{\mathrm{LT}}\mathrm{Error}_{1/k}
   &\iff k\le r.
\end{aligned}
$$

In particular, $`\mathrm{ProbError}_{1/3}\equiv_{\mathrm{LT}}\mathrm{Error}_{1/4}`$ but $`\mathrm{Error}_{1/3}\not\leq_{\mathrm{LT}}\mathrm{ProbError}_{1/3}`$, contradicting one direction of [Proposition 5.1][kihara-prob] as stated. The nonreduction holds for **every** evaluator ([`CompactGame.error_third_not_le_probError`](Positive_Trees/CompactGame.lean#L115)). The equivalence and the general classification use the oracle program numbering defined in Lean ([`CompactGame.explicit_third_equiv_four`](Positive_Trees/AdviceStrategies.lean#L306), [`CompactGame.least_error`](Positive_Trees/Consequences.lean#L74)). See the [proof and scope](RESULTS.md#compact-advice-at-the-endpoint).

For each fixed public strategy, Lean proves the equivalence of explicit strategies and well-founded trees of legal plays in both directions ([`CompactGame.front_wins_iff`](Positive_Trees/AdviceStrategies.lean#L185), [`CompactGame.back_wins_iff`](Positive_Trees/AdviceStrategies.lean#L254)). This equivalence holds for every evaluator; the classification uses [`CompactGame.oracleEval`](Positive_Trees/AdviceMachine.lean#L77).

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
- **[Barmpalias–Zhang][bz].** George Barmpalias and Xiaoyan Zhang, [*Growth and irreducibility in path-incompressible trees*](https://doi.org/10.1016/j.ic.2024.105136), *Information and Computation* **297** (2024), 105136. For question (c) and Theorem 1.2 see [arXiv:2206.15425v4][bz]. The [superseded version 2][bw-growth] is by George Barmpalias and Wei Wang.
- **[Binns][binns-hi].** Stephen Binns, [*Hyperimmunity in 2<sup>ℕ</sup>*](https://doi.org/10.1305/ndjfl/1179323269), *Notre Dame Journal of Formal Logic* **48** (2007), 293–316. Theorem 2.9 in the published version, pp. 298–299.
- **[Binns][binns-complex].** Stephen Binns, [*$`\Pi^0_1`$ classes with complex elements*](https://doi.org/10.2178/jsl/1230396923), *The Journal of Symbolic Logic* **73** (2008), 1341–1353. Definition 2.1 and Theorem 2.13 in the [author’s preprint][binns-complex].
- **[Binns and Kjos-Hanssen][bk-trees].** Stephen Binns and Bjørn Kjos-Hanssen, [*Finding paths through narrow and wide trees*](https://doi.org/10.2178/jsl/1231082316), *The Journal of Symbolic Logic* **74** (2009), 349–360. Proof of Theorem 5.8 in the [authors’ version][bk-trees].
- **[Brattka–Gherardi][bg].** Vasco Brattka and Guido Gherardi, [*Weihrauch degrees, omniscience principles and weak computability*](https://doi.org/10.2178/jsl/1294170993), *The Journal of Symbolic Logic* **76** (2011), 143–176. Theorem 8.2 in [arXiv:0905.4679v2](https://arxiv.org/abs/0905.4679v2).
- **[Brattka, Gherardi and Hölzl][bgh].** Vasco Brattka, Guido Gherardi and Rupert Hölzl, [*Probabilistic computability and choice*](https://doi.org/10.1016/j.ic.2015.03.005), *Information and Computation* **242** (2015), 249–286. Theorem 10.1 in [arXiv:1312.7305v3](https://arxiv.org/abs/1312.7305v3).
- **[Brattka, Hendtlass and Kreuzer][bhk].** Vasco Brattka, Matthew Hendtlass and Alexander P. Kreuzer, [*On the uniform computational content of computability theory*](https://doi.org/10.1007/s00224-017-9798-1), *Theory of Computing Systems* **61** (2017), 1376–1426. Theorem 5.2, Proposition 6.1 and Lemmas 7.4 and 7.12 in [arXiv:1501.00433v5](https://arxiv.org/abs/1501.00433v5).
- **[Cenzer and Hinman][ch].** Douglas Cenzer and Peter G. Hinman, [*Degrees of difficulty of generalized r.e. separating classes*](https://doi.org/10.1007/s00153-007-0058-y), *Archive for Mathematical Logic* **46** (2008), 629–647. Proposition 2.9 and the proof of Theorem 2.10 in the authors’ version.
- **[Cenzer and Remmel][cr].** Douglas Cenzer and Jeffrey B. Remmel, *Effectively Closed Sets: $`\Pi^0_1`$ Classes*, May 2017 draft, Theorem 3.3.2.
- **[Cenzer and Remmel][cr-analysis].** Douglas Cenzer and Jeffrey B. Remmel, *Index sets in computable analysis*, *Theoretical Computer Science* **219** (1999), 111–150. For the measure comparisons see [Theorem 9.5.1 of the 2017 draft][cr-index].
- **[Cholak et al.][cdgt].** Peter Cholak, Rod Downey, Noam Greenberg and Daniel Turetsky, [*Realizing computably enumerable degrees in separating classes*](https://doi.org/10.1142/9789819806584_0002), in *Higher Recursion Theory and Set Theory*, Lecture Notes Series, Institute for Mathematical Sciences, National University of Singapore **44** (2025), 19–35. See the definition on p. 2 of [arXiv:2008.10127v1](https://arxiv.org/abs/2008.10127v1).
- **[Chong et al.][clwy].** C. T. Chong, Wei Li, Wei Wang and Yue Yang, [*On the computability of perfect subsets of sets with positive measure*](https://doi.org/10.1090/proc/14413), *Proceedings of the American Mathematical Society* **147** (2019), 4021–4028. See [arXiv:1808.06082v2](https://arxiv.org/abs/1808.06082v2), §§2–4.
- **[Dorais et al.][ddhms].** François G. Dorais, Damir D. Dzhafarov, Jeffry L. Hirst, Joseph R. Mileti and Paul Shafer, [*On uniform relationships between combinatorial problems*](https://doi.org/10.1090/tran/6465), *Transactions of the American Mathematical Society* **368** (2016), 1321–1359. Theorem 4.1 and Proposition 4.5 in [arXiv:1212.0157v5](https://arxiv.org/abs/1212.0157v5).
- **[Greenberg et al.][ghpt].** Noam Greenberg, Matthew Harrison-Trainor, Ludovic Patey and Dan Turetsky, [*Computing sets from all infinite subsets*](https://doi.org/10.1090/tran/8468), *Transactions of the American Mathematical Society* **374** (2021), 8131–8160. See §1 of [arXiv:2011.03386v1](https://arxiv.org/abs/2011.03386v1).
- **[Greenberg, Miller and Nies][gmn].** Noam Greenberg, Joseph S. Miller and André Nies, [*Highness properties close to PA completeness*](https://doi.org/10.1007/s11856-021-2200-7), *Israel Journal of Mathematics* **244** (2021), 419–465. Lemma 2.6, Definition 5.2 and Theorem 5.5 in [arXiv:1912.03016v1](https://arxiv.org/abs/1912.03016v1); the lemma is numbered 2.7 in the [authors’ later version](https://people.math.wisc.edu/~jsmiller8/Papers/NearPA.pdf#page=12).
- **[Gruner and Reimann][gr].** Emma Gruner and Jan Reimann, [*A Baire Category Approach to Besicovitch’s Theorem and Measure Regularity*](https://arxiv.org/abs/2602.00940v2), preprint, 2026. Propositions 2.16, 4.5 and 4.11 and Corollary 4.6 in version 2.
- **[Hertling][hertling].** Peter Hertling, [*Surjective Functions on Computably Growing Cantor Sets*](https://doi.org/10.3217/jucs-003-11-1226), *Journal of Universal Computer Science* **3** (1997), 1226–1240.
- **[Higuchi and Kihara][hk-esmz].** Kojiro Higuchi and Takayuki Kihara, [*On effectively closed sets of effective strong measure zero*](https://doi.org/10.1016/j.apal.2014.04.013), *Annals of Pure and Applied Logic* **165** (2014), 1445–1469. Definition 1, Theorem 43 and Corollary 45 in the [authors’ version][hk-esmz].
- **[Higuchi and Kihara][hk].** Kojiro Higuchi and Takayuki Kihara, [*Inside the Muchnik degrees II: The degree structures induced by the arithmetical hierarchy of countably continuous functions*](https://doi.org/10.1016/j.apal.2014.03.001), *Annals of Pure and Applied Logic* **165** (2014), 1201–1241. Corollary 70 and Proposition 79 in [arXiv:1309.1937v1](https://arxiv.org/abs/1309.1937v1).
- **[Hirschfeldt, Jockusch and Schupp][hjs].** Denis R. Hirschfeldt, Carl G. Jockusch Jr. and Paul E. Schupp, [*Coarse computability, the density metric, Hausdorff distances between Turing degrees, perfect trees, and reverse mathematics*](https://doi.org/10.1142/S0219061323500058), *Journal of Mathematical Logic* **24** (2024), 2350005. Theorem 7.18 in [arXiv:2106.13118v1](https://arxiv.org/abs/2106.13118v1).
- **[Jockusch][jockusch].** Carl G. Jockusch Jr., *Degrees of functions with no fixed points*, in *Logic, Methodology and Philosophy of Science VIII*, Studies in Logic and the Foundations of Mathematics **126** (1989), 191–201. See also [Dorais, Hirst and Shafer, introduction](https://arxiv.org/pdf/1401.3823v2#page=1).
- **[Khan and Miller][km].** Mushfeq Khan and Joseph S. Miller, [*Forcing with bushy trees*](https://doi.org/10.1017/bsl.2017.12), *The Bulletin of Symbolic Logic* **23** (2017), 160–180. Theorem 3.2 in [arXiv:1503.08870v2](https://arxiv.org/abs/1503.08870v2).
- **[Kihara][kihara].** Takayuki Kihara, [*Lawvere-Tierney topologies for computability theorists*](https://doi.org/10.1090/btran/134), *Transactions of the American Mathematical Society, Series B* **10** (2023), 48–85. Propositions 4.2 and 4.4 and Theorem 4.7 in [arXiv:2106.03061v1](https://arxiv.org/abs/2106.03061v1). For the reduction game and Proposition 5.1 see Definitions 2.13–2.14 and pp. 70–71 in the journal, or [Definitions 2.9–2.10][kihara-game] and [§5.1][kihara-prob] in the author’s version.
- **[Nies][nies].** André Nies, [*Computability and Randomness*](https://doi.org/10.1093/acprof:oso/9780199230761.001.0001), Oxford Logic Guides **51**, Oxford University Press, 2009. See [§1.2][nies] and [Theorem 4.1.11(ii)][nies-dnc].
- **[Pauly and Fouché][pf-choice].** Arno Pauly and Willem L. Fouché, [*How constructive is constructing measures?*](https://doi.org/10.4115/jla.2017.9.c3), *Journal of Logic & Analysis* **9**:c3 (2017), 1–30. Theorem 39, Proposition 40 and Corollary 47 in the published version.
- **[Simpson][simpson].** Stephen G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press, 2009, Chapter II, “Recursive Comprehension”.
- **[Terwijn][terwijn].** Sebastiaan A. Terwijn, [*Generalizations of the recursion theorem*](https://doi.org/10.1017/jsl.2018.52), *The Journal of Symbolic Logic* **83** (2018), 1683–1690. Theorem 4.1 in [arXiv:1803.10843v1](https://arxiv.org/abs/1803.10843v1).
- **[Anglès d’Auriac et al.][ideal].** Paul-Elliot Anglès d’Auriac, Peter A. Cholak, Damir D. Dzhafarov, Benoît Monin and Ludovic Patey, [*Milliken’s tree theorem and its applications: a computability-theoretic perspective*](https://doi.org/10.1090/memo/1457), *Memoirs of the American Mathematical Society* **293** (2024), no. 1457. Lemma 2.10(1) in [arXiv:2007.09739v2](https://arxiv.org/abs/2007.09739v2).

[nies]: https://doi.org/10.1093/acprof:oso/9780199230761.003.0001
[nies-dnc]: https://doi.org/10.1093/acprof:oso/9780199230761.003.0004
[cr-index]: https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=270
[cr-analysis]: https://doi.org/10.1016/S0304-3975(98)00286-2
[cdgt]: https://arxiv.org/pdf/2008.10127v1#page=2
[simpson]: https://www.cambridge.org/core/books/abs/subsystems-of-second-order-arithmetic/recursive-comprehension/486C9DFE1F96A7C0BFAA72DFF0755EAC
[terwijn]: https://arxiv.org/pdf/1803.10843v1#page=4
[ch]: https://people.clas.ufl.edu/cenzer/files/n79.pdf#page=9
[cr]: https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=117
[kihara]: https://arxiv.org/pdf/2106.03061v1#page=15
[kihara-game]: https://www.math.mi.i.nagoya-u.ac.jp/~kihara/pdf/paper/LT-topologies.pdf#page=8
[kihara-prob]: https://www.math.mi.i.nagoya-u.ac.jp/~kihara/pdf/paper/LT-topologies.pdf#page=23
[ideal]: https://arxiv.org/pdf/2007.09739v2#page=21
[bgh]: https://arxiv.org/pdf/1312.7305v3#page=27
[gmn]: https://arxiv.org/pdf/1912.03016v1#page=11
[gr]: https://arxiv.org/html/2602.00940v2
[hk]: https://arxiv.org/pdf/1309.1937v1#page=28
[km]: https://arxiv.org/pdf/1503.08870v2#page=4
[hjs]: https://arxiv.org/pdf/2106.13118v1#page=49
[bw-open]: https://arxiv.org/pdf/2104.12066v8#page=24
[bz]: https://arxiv.org/pdf/2206.15425v4#page=2
[bw-growth]: https://arxiv.org/pdf/2206.15425v2#page=2
[pf-choice]: https://cronfa.swan.ac.uk/Record/cronfa36010/Download/0036010-08122017133427.pdf#page=22
[wang]: https://arxiv.org/html/2507.03972v1#S5
[bg]: https://arxiv.org/pdf/0905.4679v2#page=28
[bhk]: https://arxiv.org/pdf/1501.00433v5#page=15
[clwy-perfect]: https://arxiv.org/pdf/1808.06082v2#page=3
[ddhms]: https://arxiv.org/pdf/1212.0157v5#page=15
[jockusch]: https://doi.org/10.1016/S0049-237X(08)70045-4
[bw]: https://arxiv.org/pdf/2104.12066v8#page=5
[clwy]: https://arxiv.org/pdf/1808.06082v2#page=6
[clwy-question]: https://arxiv.org/pdf/1808.06082v2#page=8
[ghpt]: https://www.ams.org/tran/2021-374-11/S0002-9947-2021-08468-8/S0002-9947-2021-08468-8.pdf#page=1
[binns-hi]: https://projecteuclid.org/journals/notre-dame-journal-of-formal-logic/volume-48/issue-2/Hyperimmunity-in-2sp-%E2%84%95/10.1305/ndjfl/1179323269.pdf#page=6
[binns-complex]: https://math.dartmouth.edu/~frg/branch-preprint.pdf#page=5
[bk-trees]: https://math.hawaii.edu/wordpress/bjoern/wp-content/uploads/sites/2/2009/05/BinnsWithHyperlinks.pdf#page=14
[hertling]: https://www.jucs.org/jucs_3_11/surjective_functions_on_cmputably/Hertling_P_1.pdf#page=3
[hk-esmz]: https://www.math.cm.is.nagoya-u.ac.jp/~kihara/pdf/paper/ESMZ.pdf#page=18
