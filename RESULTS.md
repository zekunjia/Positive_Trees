# Tree constructions and proof sketches

[Main statements and notation](README.md) · [Separator degrees](DEGREES.md) · [References](README.md#references)

## Finite cuts and flows

For the Turing-ideal proofs use the [finite cut bound](README.md#finite-cuts) with the same parameters as in the statement.

**Related work.** Closed choice on $`[0,1]`$ asks for a point of a nonempty closed subset given by an enumeration of basic open sets covering exactly its complement. Pauly and Fouché [showed in Corollary 47][pf-choice] that restricting the input to sets of positive or even full Hausdorff dimension leaves its Weihrauch degree unchanged. This is the degree of $`\mathsf{WKL}`$ under uniform computable reductions. The upper bound in [Theorem 39][pf-flow] uses closed choice on Cantor space to find a flow once a feasible positive root mass is fixed. In [Proposition 40][pf-half] they construct a flow retaining half the mass of a normalized input flow, with a support tree (the nodes of positive mass) decidable relative to the input flow. The results here concern arithmetical tests on finite cuts and do not require a uniform reduction.

- **Covers.** For fixed $`s,k`$, $`B_{s,k}(T)`$ is equivalent to requiring that in every countable cylinder cover of **all** of $`[T]`$, some finite partial sum of the same weights is at least $`2^{-k}`$ (`Content.bound_iff_partial`). This is a statement about ordinary Cantor space.
- **Ordinary Hausdorff dimension.** Give distinct sequences at first disagreement $`n`$ distance $`2^{-n}`$. For each rational $`0<s\le1`$, some $`B_{s,k}(T)`$ holds exactly when $`\mathcal H^s([T])>0`$ ([`Content.exists_bound_iff_hausdorffMeasure_pos`](Positive_Trees/MetricCuts.lean#L220)). A nonsingleton covering set lies in a cylinder of the same diameter. Countably many singletons can be covered with arbitrarily small total cost, and each rounded weight is between half and all of the ordinary weight. Thus the cylinder bound implies positive Hausdorff measure. Conversely, arbitrarily cheap finite cuts give covers of arbitrarily small mesh, since even the largest summand tends to zero. Taking some positive rational exponent gives precisely positive Hausdorff dimension ([`dimPos_iff_dimH_pos`](Positive_Trees/MetricCuts.lean#L231)). This uses the full path set, not just paths coded in a given model.
- **From weak König’s lemma.** A path through the tree of finite approximations codes a flow of nonnegative masses. The root has mass $`2^{-(k+1)}`$. Each node’s mass is the sum of its children’s masses, is at most its cut weight, and is zero off $`T`$. The nodes of positive mass form a perfect subtree satisfying $`B_{s,k+1}`$. The coding maps preserve membership in a Turing ideal (`Domain.WKL.preserve_bound`, `Domain.flowMaps_of_ideal`).
- **To weak König’s lemma.** Number positions from zero. A word belongs to the padded tree if its bits at positions $`4i+1`$, read in order, form a word of the input tree and all its bits at positions $`4i+3`$ are zero. The other bits are free. For an infinite input, the padded tree satisfies $`B_{1/2,0}`$ but has measure zero. Reading positions $`4i+1`$ of any path recovers an input path (`Padding.pad_bound`, `Padding.not_positive`, `Padding.reversal`).

**Why all paths matter.** The computable tree `unpack Diagonal.code` has at least three quarters of every level and hence satisfies $`B_{1,1}`$ (`Diagonal.code_bound`, `bound_one_iff`). It has neither a computable path nor a computable perfect subtree (`Diagonal.no_computable_path`, `Diagonal.no_computable_perfect`). Thus the empty family of cylinders covers all its paths in the computable ideal, but not its full path set. For the classical construction of positive effectively closed classes consisting entirely of Martin-Löf random sequences, see [Barmpalias–Wang, p. 7][bw-random].

[Gruner and Reimann, Propositions 2.16 and 4.5][gr] give two related equivalences with $`\mathsf{WKL}_0`$ among $`\omega`$-models of $`\mathsf{RCA}_0`$. In their formulation, a cylinder cover at a fixed scale yields a finite tree estimate of no greater cost. Their second equivalence concerns approximating a prescribed value of the Hausdorff $`2^{-n}`$-measure $`H_n^s`$ from above by a nontrivial pruned closed subset. The target may be zero, and pruning alone does not require splitting: a node can have just one infinite extension.

## Finite cuts over the base theory

[`RCA.classification`](Positive_Trees/RCAClassification.lean#L108) and [`RCA.preserve_bound_iff`](Positive_Trees/RCAClassification.lean#L120) apply to models $`(M,\mathcal S)`$ with a possibly nonstandard number sort $`M`$ and a family $`\mathcal S`$ of subsets of $`M`$. Even when a height is nonstandard, the cut test must hold there, and the construction must give a single set in $`\mathcal S`$ coding the entire output.

**What Lean verifies.** [`RCA.Arithmetic`](Positive_Trees/RCANumbers.lean#L14) specifies a discretely ordered nonnegative semiring with truncated subtraction, division, powers of two, binary length (minus one), rational ceilings, pairing with projections and operations for reading and updating a finite sequence code. [`RCA.Matrix`](Positive_Trees/RCASchemes.lean#L32) generates bounded formulas in this language, with number parameters and membership in sets from $`\mathcal S`$. [`RCA.ModelsRCA0`](Positive_Trees/RCASchemes.lean#L53) requires $`\Sigma^0_1`$ induction and $`\Delta^0_1`$ comprehension. [`RCA.SigmaOne`](Positive_Trees/RCASchemes.lean#L49) represents a $`\Sigma^0_1`$ predicate by a bounded formula preceded by one unbounded existential number quantifier. The number can code a tuple of witnesses.

[`RCA.ModelsRCA0.model`](Positive_Trees/RCAModel.lean#L14) derives the closure properties used below, including least search for a witness known to exist and primitive recursion ([`RCA.ModelsRCA0.least`](Positive_Trees/RCAClosure.lean#L61) and [`RCA.ModelsRCA0.recursion`](Positive_Trees/RCARecursion.lean#L47)). For recursion, induction gives a coded computation up to each argument. Bounded induction gives agreement on common entries. Thus both equality and inequality to a proposed output have existential witnesses, and comprehension supplies the graph. No closure under arbitrary externally defined functions is assumed.

**Passage to the usual language.** As in the coding of primitive recursion in [Simpson, Chapter II][simpson], expand a model of $`\mathsf{RCA}_0`$ by provably total primitive recursive number operations. For instance, iterate the second projection of a pair and take the first projection to read an entry; rebuild the preceding pairs to update it. These operations have $`\Delta^0_1`$ graphs. Bounded collection for $`\Sigma^0_1`$ formulas allows witnesses for boundedly many computations to be bounded together, so expanded bounded formulas are $`\Delta^0_1`$ in the original language. The two schemes therefore still apply. This expansion and the inference from validity in all models to provability by two-sorted first-order completeness are metatheory outside Lean. The formal proof is semantic, not a derivation in a proof calculus.

**Coding the statements.** Prefixing a word by a leading one gives its binary code. The root is $`1`$, and the children of $`x`$ are $`2x,2x+1`$. In a [`RCA.Perfect`](Positive_Trees/RCABase.lean#L76) tree the root is present, each node has a child, and each has a descendant (possibly itself) with both children. A path is coded by the set of positions of its one-bits ([`RCA.BitPath`](Positive_Trees/RCABits.lean#L15)). A sequence of pairwise distinct paths is coded by one set of pairs $`(i,n)`$ recording the one-bits $`n`$ of each row $`i`$ ([`RCA.BitTable`](Positive_Trees/RCABits.lean#L20)). These representations are equivalent to coding the successive nodes ([`RCA.path_iff_bitPath`](Positive_Trees/RCABits.lean#L59), [`RCA.table_iff_bitTable`](Positive_Trees/RCABits.lean#L72)). See [`RCA.WeakKonig`](Positive_Trees/RCAClassification.lean#L23), [`RCA.CutTest`](Positive_Trees/RCAClassification.lean#L27) and the four principles [`RCA.PathPrinciple`](Positive_Trees/RCAClassification.lean#L34), [`RCA.SequencePrinciple`](Positive_Trees/RCAClassification.lean#L37), [`RCA.PerfectPrinciple`](Positive_Trees/RCAClassification.lean#L40), [`RCA.PositivePerfectPrinciple`](Positive_Trees/RCAClassification.lean#L43). The full standard model is an instance ([`RCA.standard_model`](Positive_Trees/RCAClassification.lean#L123)).

At height $`H`$, [`RCA.Cut`](Positive_Trees/RCACuts.lean#L15) records visited nodes and stops. Visit the root if present. At a visited node, stop or visit all its children in the tree; at depth $`H`$ one must stop. Counting only positive codes of height at most $`H`$, the stops are prefix-free and cover level $`H`$. Conversely, for a cut in the [README](README.md#finite-cuts), visit exactly the nodes through height $`H`$ with no proper prefix in the cut. An earlier dead end need not be a stop.

Put $`g_n=k+2n+2`$ and $`e_n=\lceil an/b\rceil`$. In units of $`2^{-g_H}`$, a stop at depth $`n`$ costs $`2^{g_H-e_n}`$. [`RCA.CutCost`](Positive_Trees/RCACuts.lean#L22) assigns zero to unvisited nodes and the sum of the two child costs to each visited node where the cut does not stop. [`RCA.Cut.cost`](Positive_Trees/RCACuts.lean#L36) supplies a number coding this table. Equivalently, test every number-coded table $`c`$ in which each tree node through height $`H`$ either has value at least its stopping cost or is below height $`H`$ and has value at least the sum of its two child values. The root value must be at least $`2^{g_H-k}`$. Indeed, stop whenever the table can pay the stopping cost to obtain a cut of no greater cost. Conversely, extend the exact cut costs by assigning stopping costs to unvisited tree nodes and zero off the tree ([`RCA.cutTest_iff`](Positive_Trees/RCAClassification.lean#L53)).

**From weak König’s lemma.** At depth $`n`$ use units of $`2^{-g_n}`$ and capacity $`A_n=2^{g_n-e_n}`$. For a finite height $`H`$, set $`r(x)=0`$ off the tree and $`r(x)=A_H`$ on its last level. At earlier tree nodes put

$$
r(x)=\min\left(A_n,\left\lfloor\frac{r(2x)+r(2x+1)}4\right\rfloor\right).
$$

The table $`c(x)=(r(x)+2)2^{2(H-n)}`$ meets the preceding local test. At capacity it pays for a stop. Otherwise the sum of the child values of $`r`$ is at most $`4r(x)+3`$, and adding two to each still gives at most $`4(r(x)+2)`$. Thus $`(r(1)+2)2^{2H}\ge 2^{2H+2}`$, so $`r(1)\ge 2`$. Start with $`m(1)=2`$. Distribute $`4m(x)`$ between the children, filling the left up to its bound first. Their combined bounds suffice, so $`m\le r`$ throughout ([`RCA.finite_flow`](Positive_Trees/RCAFiniteFlow.lean#L313)).

Encode $`m(x)`$ in a block of $`k+2x+3`$ bits, in order of node **code** $`x\ge1`$. This suffices since the depth is at most $`x`$. Check the root value, bounds, vanishing off the tree and conservation as soon as the relevant blocks are complete. The finite constructions give arbitrarily long strings passing these tests. Weak König’s lemma gives one flow at all heights ([`RCA.compact_flow`](Positive_Trees/RCACompact.lean#L238)).

The positive entries form a perfect subtree. Without a split for $`t`$ steps below a positive node at depth $`n`$, the surviving coefficient would be at least $`4^t`$. For $`t=b(g_n+1)`$ this exceeds $`A_{n+t}`$, since $`e_{n+t}>g_n`$ ([`RCA.flow_perfect`](Positive_Trees/RCASupport.lean#L117)). Conservation gives every cut of this subtree cost at least the root mass $`2^{-(k+1)}`$ ([`RCA.flow_bound`](Positive_Trees/RCASupportCost.lean#L86)). Thus [`RCA.PreserveBound`](Positive_Trees/RCAClassification.lean#L47) holds: for every admissible $`s,k`$, an input satisfying $`B_{s,k}`$ has a perfect subtree satisfying $`B_{s,k+1}`$. To code distinct paths, follow the leftmost branch and enumerate successive splitting levels. Row $`i`$ turns right at the corresponding split, then takes the leftmost available child thereafter ([`RCA.perfect_table`](Positive_Trees/RCAPaths.lean#L159)). Row zero supplies a single path.

**Reversal.** For the internal argument it suffices to alternate one free bit and one input bit, starting with a free bit. Keep a word if its input bits form a node of the given infinite tree. This padded tree satisfies $`B_{1/2,0}`$. Otherwise some table at height $`H`$ would have root cost less than one in unscaled units. By induction each input node at depth $`m`$ would have a padded representative at depth $`2m\le H`$ of cost less than $`2^{-m}`$. Such a representative cannot pay for a stop, so one free child costs less than $`2^{-(m+1)}`$. That child too cannot stop, and taking the required input bit preserves this strict bound. This contradicts the existence of an input node at depth $`H+1`$. Any path in the padded tree projects to a path in the original tree ([`RCA.one_wkl`](Positive_Trees/RCAPadding.lean#L288)).

**Comparison with positive measure.** Each finite-cut principle for sequences, perfect subtrees or perfect subtrees of positive dimension implies $`\mathsf{WKL}`$, hence all three measure principles $`\mathsf{P}^-`$, $`\mathsf{P}`$ and $`\mathsf{P}^+`$ ([`RCA.dimension_implies_measure`](Positive_Trees/Consequences.lean#L244)). The $`\omega`$-model of $`\mathsf{P}^+\land\neg\mathsf{WKL}`$ constructed by [Barmpalias and Wang, Theorem 1.9(c)](https://arxiv.org/pdf/2104.12066v8#page=5) satisfies all three measure principles but none of these three finite-cut principles. This single model rules out all nine converses. Lean verifies the deduction from the properties of the given ideal ([`comparison_if_countermodel`](Positive_Trees/Consequences.lean#L33)), not the existence of that model.

## Fractional and exact preservation

Keep $`s=a/b`$ and the input bound $`2^{-k}`$ as above. In [`RCA.FractionTest`](Positive_Trees/RCASlack.lean#L14), retaining a fraction $`u/v`$ means that every cut has cost at least $`(u/v)2^{-k}`$, tested by cross multiplication. [`RCA.ExactAt`](Positive_Trees/RCAPreservation.lean#L19) asks for a perfect subtree satisfying the original bound, not for equality of two infima.

**Any positive rational fraction below one.** Increase each $`g_n`$ by $`p`$. The same rounding estimate permits a root coefficient $`4\cdot 2^p-2`$, giving mass $`(1-2^{-p-1})2^{-k}`$. For $`0<u<v`$, take $`p=v`$. Weak König’s lemma gives the required support. Conversely, when $`s,k`$ vary, the existence of the perfect subtree alone gives weak König’s lemma ([`RCA.fraction_at_iff`](Positive_Trees/RCASlack.lean#L85), [`RCA.preserve_fractions_iff`](Positive_Trees/RCASlack.lean#L92)).

Even for fixed $`s<1`$ and $`k`$, pad an arbitrary infinite tree, leaving a free bit whenever $`e_n=\lceil sn\rceil`$ increases and copying an input bit otherwise. At height $`H`$, take one input node of length $`H-e_H`$. Its $`2^{e_H}`$ representatives give a lower bound of one: a stop at depth $`n`$ covers at most $`2^{e_H-e_n}`$ representatives. This argument requires no path through the input. Since $`n-e_n`$ is unbounded, a path through any perfect output projects to a path through the input ([`RCA.fixed_fraction_iff`](Positive_Trees/RCAReverseFraction.lean#L243)). This reversal uses unrestricted inputs.

**One subtree for all fractions.** This is equivalent to exact preservation. If a cut costs $`d`$ integer units but needs at least $`d+1`$, it fails already for the fraction $`(d+1)/(d+2)`$ ([`RCA.cutTest_iff_all_fractions`](Positive_Trees/RCASlack.lean#L99)). This applies also at nonstandard heights, since the fractions range over the model.

[`RCA.ModelsACA0`](Positive_Trees/RCAComprehension.lean#L28) adds arithmetical comprehension. Equivalently, for each coded binary relation $`P`$ the set $`\{i:\exists t\,P(i,t)\}`$ is coded ([`RCA.aca_iff_projection`](Positive_Trees/RCAComprehension.lean#L40)). With this closure, choose the leftmost paths through the flow approximation trees for **all** shifts $`p`$ in a single coded family ([`RCA.uniform_paths`](Positive_Trees/RCAExactPaths.lean#L89)). Their supports have a coded union, which is perfect since every node already splits further in one support. Every cut of the union costs at least the mass of each flow, so the union retains the exact bound ([`RCA.exact_upper`](Positive_Trees/RCAExact.lean#L64)).

**Reversal on pruned inputs.** Given $`P`$, construct a pruned tree whose every exact perfect output codes its projection. Call a step an increase if $`e_{n+1}=e_n+1`$ and a plateau otherwise. A node marked *full* has both children at increases and only its left child at plateaux, with the same mark.

For $`k>0`$ follow only left children until the step first reaching $`e_{n+1}=k`$. For $`k=0`$ use the first plateau instead (here $`s<1`$); before it attach a full right child at each step along the leftmost branch. At the designated step put the marks $`S_1,F_0`$ on the two children. Thereafter each plateau just copies a mark to its left child. At increases use these rules:

- $`S_i`$ has children $`S_{i+1},F_i`$; $`F_i`$ has children $`L_{i,0},R_{i,0}`$.
- $`L_{i,t},R_{i,t}`$ continue on the left with $`t`$ increased by one. Exactly one gets a full right child: $`R_{i,t}`$ if $`P(i,j)`$ holds for some $`j\le t`$, and $`L_{i,t}`$ otherwise.

At depth $`n`$ put $`w=2^{-e_n}`$. Apply backward induction to a local certificate table as above, measuring entries in unscaled units. In the certificate obtained from a cut, unvisited tree nodes are charged their stopping costs, not zero ([`RCA.certificate_of_cut`](Positive_Trees/RCACuts.lean#L57)). This gives at least $`w`$ at each full node and for each matched pair $`L,R`$ combined, and at least $`w/2`$ at either $`S`$ or $`F`$. In particular the two designated children together pay their common weight. Propagating back to the root gives $`B_{s,k}`$ ([`RCA.Reverse.Lab.bound`](Positive_Trees/RCAReverseLower.lean#L118)).

At height $`H`$ with $`m=e_H\ge k`$, the width is at most $`2^{m-k}+m+1`$, and for $`k>0`$ it is exactly $`2^{m-k}+m-k+1`$ ([`RCA.Reverse.Lab.width`](Positive_Trees/RCAReverseLoss.lean#L22)). Omitting a full node at depth $`n`$ loses $`2^{m-e_n}`$ nodes at height $`H\ge n`$. For sufficiently large $`H`$ this exceeds $`m+1`$, leaving fewer than the required $`2^{m-k}`$ nodes. Thus every full node survives ([`RCA.Reverse.Lab.live`](Positive_Trees/RCAReverseLoss.lean#L57)). For each $`i`$, use the right child created when $`F_i`$ first branches, marked $`R_{i,0}`$. If $`\exists j\,P(i,j)`$, this node has a full descendant and therefore survives. Otherwise it has only one infinite continuation and cannot belong to a perfect subtree ([`RCA.Reverse.decode`](Positive_Trees/RCAReverseDecode.lean#L213)).

Thus exact preservation is equivalent to arithmetical comprehension even for these pruned inputs ([`RCA.exact_at_iff`](Positive_Trees/RCAThreshold.lean#L16), [`RCA.half_width_iff`](Positive_Trees/RCAThreshold.lean#L33)). Only $`s=1,k=0`$ is exceptional: the level cuts force the full tree ([`RCA.full_of_cutTest`](Positive_Trees/RCAExactFull.lean#L105)).

**Comparison.** [Chong, Li, Wang and Yang, Proposition 2.2](https://arxiv.org/pdf/1808.06082v2#page=2) obtain a low perfect subtree of a computable positive tree with arbitrarily small additive loss in measure. [Gruner and Reimann, Corollary 4.6 and Proposition 4.11, preprint v2][gr] compare a closed set with a **pruned** subset of equal fixed-scale content. Among $`\omega`$-models they obtain $`\mathsf{WKL}_0`$ when the original content exists as a real, and $`\mathsf{ACA}_0`$ without that assumption. Here the input may already be pruned; the output must be **perfect** and retain a specified lower bound on finite cuts. No real coding the content is required.

## Further results

### Simultaneous choices of cylinders

At precision $`i`$, call a word $`\sigma`$ accurate for a positive tree $`T`$ if for every $`m`$, including zero, at least a fraction $`1-2^{-(i+3)}`$ of its extensions by $`m`$ bits belong to $`T`$. For each individual precision, such a word exists (`Density.individual`). More generally [`RCA.Density.individual`](Positive_Trees/RCADensityIndividual.lean#L112) works in every base model for any internal rational error $`0<a/b<1`$. If each word fails, collect the witnessing heights for all words of a level and pass to their maximum. Relative densities cannot increase as the height increases. The new level has density at most $`1-a/b`$ times the previous density. Iteration by $`\Sigma^0_1`$ induction contradicts the positive lower bound.

**In models of the base theory.** Requiring a coded sequence of accurate words, or just a coded sequence of finite lists each containing an accurate word, is equivalent to arithmetical comprehension ([`RCA.Density.classification`](Positive_Trees/RCADensity.lean#L75)). List lengths are internal and need no common bound. Both reversals still hold on trees with at least three quarters of every level that contain the fixed perfect tree of words with a one at each even position ([`RCA.Density.fixed_perfect`](Positive_Trees/RCADensity.lean#L15)).

Arithmetical comprehension decides whether a word fails at some height, so one can choose the least code of an accurate word at each precision. Conversely, to project a coded predicate $`P(e,t)`$, for each $`e`$ with first witness $`t`$ exclude the block of $`e+3`$ zeros beginning at position $`2t`$ as soon as the block fits. This is a bounded test; the total fraction lost is at most $`\sum_e 2^{-(e+3)}=1/4`$, and no excluded block occurs in the fixed tree. If $`t`$ exists, every word of length at most $`t`$ loses at least the fraction $`2^{-(e+3)}`$ of its extensions at that block. Hence a good word at precision $`e+1`$ has length greater than $`t`$. Searching below the maximum candidate length in that row decides the projection. This gives [`RCA.Density.reversal`](Positive_Trees/RCADensity.lean#L65) by the projection criterion for arithmetical comprehension.

**Abstract families over the natural numbers.** Fix a family $`F`$ specifying which Boolean tests on words, binary predicates, decision functions, word sequences and sequences of finite lists are available. A test need not define a tree. Under the five closure assumptions below, the following three principles are equivalent ([`Density.Family.simultaneous`](Positive_Trees/Density.lean#L71)):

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

- **From $`\mathsf{P}`$ to $`\mathsf{P}^-`$.** Starting at the root of a perfect subtree, search in a fixed computable enumeration for an extension with both children in the subtree. Repeat from each chosen child. For path $`n`$, take the left child at the first $`n`$ splits, the right child at the next split, and the left child thereafter. The paths diverge at their first different choice, and their table is computable from the subtree code ([`Search.pathTable_computes`](Positive_Trees/Extraction.lean#L103), [`PPlain.minus`](Positive_Trees/Extraction.lean#L139)).
- **Countably many trees.** Given a positive tree $`W`$ and a sequence of positive trees $`(T_i)`$, [`Translations.master`](Positive_Trees/Requests.lean#L34) gives one sequence of distinct paths through $`W`$ that computes a sequence of distinct paths through each $`T_i`$. For each $`i`$, prepend the same finite word $`w_i`$ to every path in the original sequence ([`Translations.exists_arrays`](Positive_Trees/Translations.lean#L185), [`Translations.computes_translate`](Positive_Trees/Requests.lean#L12)). No uniform choice of these words is asserted.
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

The three conclusions about sequences, enumerable pruned trees and perfect subtrees hold together both for the given oracle set and after adjoining almost every single fair real ([`Packet.simultaneous_restrictions`](Positive_Trees/Consequences.lean#L57)). One can first adjoin a sequence of distinct paths through a specified positive tree and obtain the same conclusions at depth $`d+1`$ ([`Packet.restriction_after_solution`](Positive_Trees/Consequences.lean#L61)).

Given countably many other positive trees $`C_k`$, [`Translations.master_preserving`](Positive_Trees/Requests.lean#L44) lets us choose the same $`G`$ so that, for each $`k`$, prefixing every row with a word $`w_k`$ gives a sequence of distinct paths through $`C_k`$. No uniform computation of $`w_k`$ from $`k`$ and $`G`$ is asserted.

**Example.** Given any sequence $`(C_k)`$ of positive trees, there is a code $`G`$ for a sequence of distinct paths through $`S`$ such that:

- For every $`k`$, $`G`$ computes a sequence of distinct paths through $`C_k`$.
- $`G`$ computes no perfect subtree of $`S`$.
- The closure of the range of every $`G`$-computable sequence of paths through $`S`$ has only finitely many accumulation points.

For [`separate_choices`](Positive_Trees/Nonuniform.lean#L34), take $`T=S`$ and repeat the triple $`(S,0,\varnothing)`$ in `Translations.master_preserving`. Here $`G`$ may depend on the list. The last two conclusions follow from `Packet.excludes` and `Packet.array_rank` at depth one.

### Why the reductions cannot be uniform

A list of trees $`(C_i)`$ is uniformly computable if one algorithm decides $`\sigma\in C_i`$ given $`i,\sigma`$. A *table of paths* is one real coding the bits $`Y_i(r)`$ by pairs $`(i,r)`$, where $`Y_i\in[C_i]`$ for every $`i`$.

**Quantitative form.** Fix a computable tree $`T`$ and a [finite cut bound](README.md#finite-cuts) $`B_{s,k}(T)`$. There is a uniformly computable list $`(C_i)`$ with $`\mu([C_i])\ge 1/2`$ for all $`i`$ such that, for **any** paths $`Y_i\in[C_i]`$, every oracle computing just $`i\mapsto Y_i(0)`$ computes a perfect subtree $`R\subseteq T`$ satisfying $`B_{s,k+1}(R)`$ ([`first_bits_preserve_bound`](Positive_Trees/Nonuniform.lean#L49)). The list may depend on $`T,s,k`$.

At $`s=1`$, if $`\mu([T])\ge 2^{-k}`$, a single table of paths therefore suffices to compute $`R`$ with $`\mu([R])\ge 2^{-(k+1)}`$ ([`table_preserves_measure`](Positive_Trees/Nonuniform.lean#L66)). This retains half the **given lower bound**, not necessarily half the actual measure. For the fixed tree $`S`$, [`Small.code_bound`](Positive_Trees/Small.lean#L144) gives $`4\lvert S\cap 2^n\rvert\ge 3\cdot 2^n`$ at every level, hence $`\mu([S])\ge 3/4`$ by [`Fair.measure_ge_of_levels`](Positive_Trees/RandomStep.lean#L67). In particular, the level bound holds for $`k=1`$, yielding $`\mu([R])\ge 1/4`$. For a computable positive tree, fixing any such $`k`$ gives [`uniform_paths_compute_perfect`](Positive_Trees/Nonuniform.lean#L83); no algorithm for finding $`k`$ is assumed.

**Proof.** The [flow construction](#finite-cuts-and-flows) gives a computable infinite binary tree $`U`$ such that every path through it computes a perfect subtree with the asserted bound ([`ChoiceTree.flow_instance_of_bound`](Positive_Trees/FlowChoice.lean#L18)). Apply the half-measure construction of [Dorais, Dzhafarov, Hirst, Mileti and Shafer, Theorem 4.1][ddhms], with a different tie convention. For the underlying parallel binary choice argument see [Brattka and Gherardi, Theorem 8.2][bg].

Index the trees by finite binary words $`\sigma`$. Call a word *live* if it has arbitrarily long extensions in $`U`$. At stage $`m`$, check for each bit $`b`$ whether $`\sigma b`$ has an extension in $`U`$ by $`m`$ bits. At the first failure forbid that bit, breaking ties by forbidding zero, and ignore later failures. Put the empty word in $`C_\sigma`$ and admit a nonempty word of length $`n`$ if its first bit was not forbidden at any stage $`m<n`$. This gives a single decision procedure for all the trees and leaves at least one whole first-bit cylinder.

At a live word only a nonlive child can be forbidden, and every nonlive child is eventually detected. Starting at the root, repeatedly append $`Y_\sigma(0)`$ to the current word $`\sigma`$. This computes a path through $`U`$ from the first bits alone ([`ChoiceTree.encode_path`](Positive_Trees/HalfChoice.lean#L138)).

For the positive-measure conclusion alone, one can instead use the computably bounded tree of approximations in [Chong, Li, Wang and Yang, Corollary 2.3(1) and the preceding proof][clwy-perfect]. Encode each coordinate by a binary block of positive length fixed by its computable bound. A partial block can be tested by finite search over its completions.

**One list and one oracle.** For $`T=S`$, [`nonuniform_choices`](Positive_Trees/Nonuniform.lean#L130) gives a uniformly computable list of trees of measure at least $`1/2`$ for which no oracle avoiding perfect subtrees of $`S`$ can compute even one path per tree uniformly. The combined corollary [`separate_but_not_uniform`](Positive_Trees/Nonuniform.lean#L151) gives this list and a single $`G`$ satisfying all three conclusions of the example. For each $`i`$, some finite word $`w_i`$ prefixed to every row of $`G`$ yields a $`G`$-computable sequence of distinct paths through $`C_i`$. But $`G`$ cannot compute suitable words uniformly in $`i`$: prefixing row zero would give a single table of paths.

This distinction matters for Problem 10. Sequential weak weak König’s lemma asks for one coded sequence choosing a path from each tree on a given list of positive trees. Over $`\mathsf{RCA}_0`$ it implies $`\mathsf{WKL}`$ even when every tree on the list is required to have measure at least $`1/2`$ [by Dorais et al., Theorem 4.1(2) and its proof][ddhms]. In contrast, $`\mathsf{P}^-`$ gives a sequence of distinct paths for each tree separately. A Turing ideal need not contain the countable join of those sequences.

### Proof of preservation

Adjoining almost any single real, with respect to fair-coin measure, preserves the invariant at the same depth (`RandomInvariant.step`). A countable intersection of sets of measure one still has measure one. Thus, at each finite step, almost every next path preserves all the invariants and differs from the paths already chosen. This finite construction alone does not control computations from a code for the whole sequence.

In the Lean proof, each forcing condition fixes a finite list of actual paths and a compact set of positive measure for subsequent choices (`Stem.initial_many`). A completion keeps that list and takes every later row from the compact set. Below the initial condition a further requirement keeps the list free of repetitions and preserves each old invariant when its entries are adjoined as oracles. Fix one triple $`(S,d,O)`$. Suppose a condition forces a program using $`O`$ and the sequence code to enumerate a family violating its invariant at depth $`d+1`$. The proof constructs a family enumerable using just $`O`$ and the finite list. This family fails the eventual test at depth $`d`$. For each clopen set omitted from this family, one can restrict the compact set so that the program also omits that clopen set on every completion. A single positive lower bound on the measure of the restriction works for all these omissions (`Packet.Program.transfer_step`).

The key is to retain enough such restrictions after extending the finite list (`Stem.refine_mix`). A finite selection argument bounds the number of exceptional cylinders independently of the fine level (`LabelSelection.select`). The extra deletion step in the depth-$`d+1`$ test then contradicts the forced assertion (`Packet.cannot_pass`). Enumerating the programs for all the triples together and extending the finite lists to arbitrary lengths yields the desired sequence code (`Stem.generic_many`).

### Scheduled arrays and randomness

The simultaneous preservation theorem also holds with the [prescribed pattern of agreements and departures](#sequences-of-paths) for some $`b\ge1`$ ([`Packet.scheduled_many`](Positive_Trees/SchedulePreservation.lean#L43)). Here is how one keeps enough choices for the proof. At length $`h`$ the remaining compact set lies in a single cylinder of length $`\ell_h`$ and has relative measure greater than $`\delta_h=2^{-(h+2)}`$ there. Each earlier row departs from every point of this set at its required interval. Discard, for each $`j>h`$, cylinders of length $`\ell_j`$ in which the set has relative measure at most $`\delta_j`$. The relative loss is at most $`\sum_{j>h}\delta_j=\delta_h`$ ([`Schedule.thin`](Positive_Trees/ScheduleMass.lean#L113)). Around any surviving point, the next cylinder occupies at most $`\delta_j`$ of the current cylinder, leaving positive measure from which to choose a departing row. At each finite step adjoining almost any such row preserves all the old invariants at their old depths.

At arbitrarily late stages one can pass to cylinders of relative density greater than $`31/32`$ ([`Schedule.dense_at`](Positive_Trees/ScheduleMass.lean#L149)). For omissions in the enumeration argument one now tests finite lists of rows for the required departures, including agreement with a further row ([`Schedule.transfer_step`](Positive_Trees/ScheduleSafe.lean#L109)). The allowance $`\delta_h`$ can be made smaller than the fixed positive fraction needed to refine the compact set ([`Schedule.ample_long`](Positive_Trees/ScheduleDenial.lean#L16)). This gives [`Schedule.preserve`](Positive_Trees/SchedulePreservation.lean#L16) for the scheduled conditions in Lean. The limit sequence determines the accumulation point: bit $`r`$ is bit $`r`$ of row $`r+1`$.

One may also specify countably many closed sets $`C_k`$ of positive measure. With neither the schedule nor a prefix of the array code prescribed, for each $`k`$ one can prefix a single word $`v_k`$ to **every** row of the same array to obtain paths in $`C_k`$ ([`Translations.scheduled_closed_requests`](Positive_Trees/ScheduleRequests.lean#L60)).

Now fix the schedule and a finite prefix of the array code. Suppose the input tree is computable, its paths have a common deficiency bound, and some scheduled array in the tree realizes the prefix. Suppose also that for every path and every scheduled interval there is another path that first differs from it in that interval. Then there is a scheduled array $`G`$ realizing that prefix and meeting all requests on a **common tail** ([`Schedule.prescribed_of_deficiency`](Positive_Trees/ScheduleSupport.lean#L114)). Writing $`G_j`$ for row $`j`$ of this array and $`v^\frown X`$ for the result of prefixing $`v`$ to $`X`$, we have

```math
\exists h\quad \forall k\quad \exists v_k\quad \forall j\ge h\quad v_k^\frown G_j\in C_k.
```

The starting row $`h`$ is the same for every request. The word $`v_k`$ may depend on $`k`$; no uniform computation of these words from the array is asserted. In the unrestricted construction above one can take $`h=0`$.

**Bounded deficiency.** A prefix-free machine is a partial computable function on binary words whose domain is prefix-free. It is optimal if it simulates every such machine with a constant additive overhead in program length. Lean constructs one ([`Deficiency.exists_optimal_function`](Positive_Trees/ProperPrograms.lean#L120)). For a fixed optimal machine $`U`$, write $`K_U(\sigma)`$ for the shortest program length for $`\sigma`$. Lean expresses the assertion that every path of a tree is Martin-Löf random as follows: for each path $`X`$ there is a constant $`c_X`$ such that $`n-K_U(X\upharpoonright n)\le c_X`$ for every $`n`$ ([`Deficiency.PathRandom`](Positive_Trees/ProperProtection.lean#L19)). The equivalence of this complexity characterization with the definition by Martin-Löf tests is not formalized here.

For each integer $`c\ge1`$, the computable tree $`T_c`$ rejects a word of length $`n`$ if, in the first $`n`$ stages of enumerating the graph of $`U`$, a prefix has been described with deficiency greater than $`c`$. Its paths are exactly those with deficiency at most $`c`$ ([`Deficiency.path_iff`](Positive_Trees/ProperMachine.lean#L35); the Lean index is $`c-1`$). Disjointness of program cylinders bounds the excluded fraction by $`2^{-(c+1)}\le1/4`$. A computably enumerable family of clopen sets meeting $`[T_c]`$ cannot contain arbitrarily small sets: describing a word by its rank in a sufficiently small effectively selected cover would violate this bound on deficiency. This initializes the invariant at depth zero ([`Deficiency.initial`](Positive_Trees/ProperInitial.lean#L121)). In particular $`T_2`$ can itself witness the separation ([`Deficiency.separation`](Positive_Trees/ProperEndpoint.lean#L38)).

Use $`T_2`$ as the input and **all** $`T_c`$ as targets. The scheduled array computes its pruned tree of prefixes, which has a primitive recursive lower bound on level widths tending to infinity and a unique accumulation point in its path set. Every pruned tree of uniformly bounded deficiency computable from this tree has just finitely many accumulation points in its path set, by the depth-one conclusion. If a computed perfect tree had only random paths, its path set would be covered by the closed sets $`[T_c]`$. By the Baire category argument, some nonempty relatively open piece would be contained in one $`[T_c]`$. Restriction to a cylinder in this piece gives a computed perfect tree of uniformly bounded deficiency, a contradiction. Both conclusions persist for the join with almost every real, by countable intersection ([`Deficiency.exists_protected`](Positive_Trees/ProperEndpoint.lean#L24)).

There is also a single uniformly computable list of trees of measure at least $`1/2`$ for which the scheduled array in $`T_2`$ supplies all separate translations but no path table. Even for any one fixed row there is no sequence of suitable prefix words computable from the array ([`Deficiency.scheduled_separate_but_not_uniform`](Positive_Trees/ScheduleNonuniform.lean#L49)).

For the terminology and question (c), see George Barmpalias and Xiaoyan Zhang, [*Growth and irreducibility in path-incompressible trees*](https://doi.org/10.1016/j.ic.2024.105136), *Information and Computation* **297** (2024), 105136. Their [Theorem 1.2, p. 2](https://arxiv.org/pdf/2206.15425v4#page=2) gives a pruned tree of uniformly bounded deficiency with an unbounded computable lower bound on its level widths. No computation from this tree with computably bounded oracle use produces a perfect tree all of whose paths are random. [Barmpalias and Wang, Theorem 1.2 in the superseded version 2](https://arxiv.org/pdf/2206.15425v2#page=2) already stated the noncomputation assertion without that bound. We give an independent proof and make no priority claim for this assertion.

## PA degrees and uniform path tables

An oracle has **PA degree** if it computes a path through every infinite computable binary tree ([`PADegree`](Positive_Trees/PADefs.lean#L11)). The Lean statements allow a set of oracle tapes (`Tapes`); an ordinary real oracle $`A`$ is represented by the singleton containing its bit function (`tape`).

**Path table characterization** ([`pa_family`](Positive_Trees/PADegree.lean#L15)). For every real $`q<1`$ there is a uniformly computable list $`(C_e)`$ of binary trees, each with $`\mu([C_e])\ge q`$, such that an oracle computes a single table of paths through this list **if and only if it has PA degree**.

The same list works for **all** computable positive trees. In fact, for any computable $`T`$ satisfying $`B_{s,k}(T)`$, a PA oracle computes a path through the corresponding tree of flow codes and hence a perfect subtree $`R\subseteq T`$ satisfying $`B_{s,k+1}(R)`$ ([`PADegree.perfect_of_bound`](Positive_Trees/PADegree.lean#L41)).

**Proof.** Fix a standard enumeration $`(\varphi_e)`$ of the partial computable functions on the natural numbers. Lean uses Mathlib’s `Nat.Partrec.Code` numbering. A **diagonally noncomputable function** with range bounded by $`d`$ is a total function $`f:\mathbb N\to\{0,\ldots,d-1\}`$ such that $`f(e)\ne\varphi_e(e)`$ whenever $`\varphi_e(e)`$ is defined ([`FiniteDNC`](Positive_Trees/PADefs.lean#L16)).

Choose $`m\ge 1`$ with $`1-2^{-m}\ge q`$ and put $`d=2^m`$. Only $`m`$ is needed to compute the list. Admit every word of length less than $`m`$ to $`C_e`$. For a word of length $`n\ge m`$, use the stage-$`n`$ approximation to $`\varphi_e(e)`$ (`Nat.Partrec.Code.evaln`). Reject the word exactly when this approximation returns the integer represented by the first $`m`$ bits of the word, most significant bit first. Rejection persists under extension. At most one length-$`m`$ cylinder is removed from the path set.

Given a table, read the first $`m`$ bits of row $`e`$ as $`f(e)`$. If $`f(e)=\varphi_e(e)`$, every sufficiently long prefix of that row would be rejected. Conversely, write each $`f(e)`$ in exactly $`m`$ bits and append zeros forever. This gives the equivalence between computing a table and computing a $`d`$-valued diagonally noncomputable function ([`dnc_family`](Positive_Trees/PAFamily.lean#L226)).

For every fixed $`d\ge 2`$, computing such a function characterizes PA degree ([`pa_iff_finite_dnc`](Positive_Trees/FiniteDNC.lean#L87); [Jockusch, Theorem 5][jockusch], proof credited to Friedberg; [Brattka, Hendtlass and Kreuzer, Proposition 6.1][bhk]). The proof in Lean reduces the range to two values. In the binary case ([`pa_iff_binary_dnc`](Positive_Trees/PABinary.lean#L134)), the tree of finite approximations to diagonally noncomputable functions gives one direction. For the converse, from a binary diagonally noncomputable function one can compute, for each given partial computable function, a binary function disagreeing with it wherever it is defined ([`FiniteDNC.avoid`](Positive_Trees/DNC.lean#L14)). Apply this to the search for a child with no arbitrarily long extensions. Avoiding the child found by the search gives a path.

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

**Earlier work.** [Greenberg, Miller and Nies, Definition 5.2 and Theorem 5.5][gmn-pa] already give a non-PA oracle computing, separately for each computable positive tree, a nonempty subtree with positive path measure above every node. Such a subtree is perfect: a single path has measure zero, so every node has two incompatible extensions. In particular their oracle computes a perfect subtree of $`S`$, whereas the oracle here avoids every such subtree.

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

```math
q\lt t_d \quad\text{or}\quad (q=t_d \text{ and } d \text{ is a power of two}).
```

In every affirmative case one program suffices for a suitable family ([`dnc_extraction_threshold`](Positive_Trees/ExtractionThreshold.lean#L40), [`dnc_extractor_family`](Positive_Trees/SharpExample.lean#L89)). In the other direction, no finite list covers any uniformly computable family in which every row has measure strictly above $`t_d`$. If $`d`$ is not a power of two, the weak inequality $`\mu([T_i])\ge t_d`$ already suffices for this impossibility ([`no_finite_dnc_above_threshold`](Positive_Trees/ExtractionThreshold.lean#L14)).

**Why the threshold occurs.** Suppose a finite list covers a uniformly computable sequence with all measures strictly above $`t_d`$, or at least $`t_d`$ when $`d`$ is not a power of two. On input $`e`$, consider $`n\times n`$ binary arrays specifying the first $`n`$ bits of the first $`n`$ rows. Mark an array with each output below $`d`$ witnessed by a bounded simulation of a listed program on input $`e`$ using only the specified bits. Give it all marks if a bounded search witnesses a row prefix outside its tree. These are computable finite tests. For each infinite table, either a row leaves its tree or a listed program succeeds. In both cases a finite set of bits witnesses a mark that persists at all later stages. Compactness of the space of all binary tables gives one stage $`n`$ at which every array has a mark.

Consider products $`\prod_{i<n} A_i`$ where each $`A_i`$ contains more than $`t_d 2^n`$ words of length $`n`$. Any $`d`$ such products intersect: in each row the union of the excluded sets contains fewer than $`2^n`$ words. Hence there is a mark that occurs somewhere in **every** such product. Otherwise, choosing one product missing each mark gives an intersection with no mark. Search for a stage and such a mark on input $`e`$. At an index $`e`$ of this search, the chosen mark equals $`\varphi_e(e)`$.

Now take $`A_i`$ to consist of the words $`w`$ of length $`n`$ with $`\mu([T_i]\cap[w])>0`$. Their proportion is at least $`\mu([T_i])`$. It is dyadic, so it cannot equal $`t_d`$ unless $`d`$ is a power of two. Thus this product contains an array with the chosen mark. No row prefix in the array has been rejected, so an actual program gives the forbidden answer on every extension.

In each affected row choose an extension $`v`$ of the selected word such that $`\mu([T_i]\cap[v])/\mu([v])>t_d`$. This is possible by density because the selected cylinder carries positive path measure. Pass to the trees of suffixes above these prefixes and leave the other rows unchanged. Only finitely many words need to be stored, so the new family is uniformly computable. Prepending the words converts any new table into an old one on which the identified program fails. Composing the remaining programs with this conversion gives a shorter covering list. Iteration is impossible since the product is nonempty.

**Examples below and at the bound.** For $`q<t_d`$ choose $`r,b`$ with $`b>0`$, $`2^r\le db`$ and $`1-b/2^r\ge\max(q,1/4)`$. For large $`r`$ one may take $`b=\lfloor 2^r/d\rfloor+1`$. Label the length-$`r`$ block representing $`k`$ by $`\lfloor k/b\rfloor`$. In row $`e`$ exclude the blocks labelled $`\varphi_e(e)`$ if that value is defined. The stage construction removes at most $`b`$ cylinders per row. Reading the labels computes a member of $`\mathrm{DNC}_d`$ on every table. When $`d=2^r`$, taking $`b=1`$ attains equality.

### Individually computable and arbitrary trees

Now suppose only that each $`T_i`$ is computable, with no uniform procedure required to decide membership given $`i`$ and a word. The same existence question has the answer

```math
q\lt t_{d+1} \quad\text{or}\quad (q=t_{d+1} \text{ and } d+1 \text{ is a power of two}).
```

This holds both for individually computable trees ([`individual_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L34)) and with no computability assumption on the trees ([`arbitrary_extraction_threshold`](Positive_Trees/IndividualThreshold.lean#L11)). For binary output every $`q<2/3`$ is possible with one program and individually computable trees ([`individual_binary_extractor`](Positive_Trees/IndividualThreshold.lean#L50)). If every row has measure at least $`2/3`$, every finite list fails on a common table, even for arbitrary trees ([`no_finite_binary_dnc_arbitrary`](Positive_Trees/ArbitraryUpper.lean#L149)). For three outputs the bound $`3/4`$ is attainable.

**Why one more label suffices** ([`individual_extractor_family`](Positive_Trees/IndividualLower.lean#L75)). Use the block construction above with $`d+1`$ in place of $`d`$. Reserve label $`d`$ for waiting. If $`\varphi_e(e)`$ diverges, forbid label $`d`$ in row $`e`$. If it converges to $`z`$, forbid label $`z`$ if present. Each row can be computed with the excluded label fixed in advance. The choice of which label to exclude need not be computable in $`e`$.

On input $`e`$, read the label of the first block of row $`e`$. Return that label if it is below $`d`$. For label $`d`$, wait for $`\varphi_e(e)`$ to converge and return $`1`$ if its value is zero, $`0`$ otherwise. This wait always ends on a valid table and the answer differs from the diagonal whenever it is defined.

**Why a higher bound is impossible** ([`no_finite_dnc_arbitrary`](Positive_Trees/ArbitraryUpper.lean#L133)). Suppose every row has measure strictly above $`t_{d+1}`$, or at least $`t_{d+1}`$ if $`d+1`$ is not a power of two. Mark arrays only by witnessed program outputs: there is no effective test for leaving an arbitrary tree. By compactness of the product of the path sets, at some stage every array whose row cylinders all carry positive path measure has a mark. Indeed each such array extends to a path table, and a finite subcover bounds the required computations.

Call a product large if each factor contains more than $`t_{d+1}2^n`$ words of length $`n`$. The product of the positive-measure choices is large by the dyadic argument above. If each output were absent from some large product, these $`d`$ products and the product of positive-measure choices would have a common array. It would have a mark and yet miss every mark. Thus the finite search for a mark occurring in every large product terminates, without needing to decide which words carry positive measure. At its own index this search again forces one listed program to fail. Restricting the affected rows as before, now with target $`t_{d+1}`$, shortens the list. This argument uses just the finitely many chosen prefixes to convert tables; it does not require a computable presentation of the trees.

**An explicit binary example.** There is a sequence of individually computable trees, each of path measure at least $`5/8`$, for which one program works on every path table ([`individual_trees_extractor`](Positive_Trees/NonuniformFamily.lean#L133)). Divide the eight three-bit words into classes $`A,B,C`$ of sizes $`3,2,3`$. In row $`e`$ forbid $`C`$ if $`\varphi_e(e)`$ is undefined, $`A`$ if it is zero, and $`B`$ otherwise. Output $`0`$ on $`A`$ and $`1`$ on $`B`$. On $`C`$ wait for $`\varphi_e(e)`$, returning $`1`$ if it is zero and $`0`$ otherwise. The wait terminates on every valid table. Each tree is computable from its finite forbidden list, but the sequence is not uniformly computable.

### Computing paths from the measures

For any uniformly computable sequence of positive trees, suppose there are uniformly computable nonnegative rationals $`b_{i,k}`$ with $`\sup_k b_{i,k}=\mu([T_i])`$. Then there is a computable path table ([`computable_table_of_lower_mass`](Positive_Trees/SupportTestTable.lean#L130)). In particular this applies to uniformly computable positive measures, even without a common positive lower bound. No program using a computable table as its only oracle computes a member of $`\mathrm{DNC}_d`$ ([`no_dnc_of_computable_table`](Positive_Trees/SupportTestTable.lean#L141)): otherwise an index of the resulting computable function contradicts diagonal avoidance.

Indeed the measure of $`[T_i]`$ outside a cylinder $`[w]`$ has decreasing upper bounds from the tree levels. The cylinder carries positive path measure exactly when one such upper bound is smaller than some $`b_{i,k}`$. Starting with the empty word, search in parallel for evidence of positive measure for its two children and continue with a child for which evidence is found. Compare the single-class argument of [Cenzer and Remmel, Theorem 3.3.2][cr].

### Related results

For the half-measure construction see [Dorais et al., Theorem 4.1][ddhms]. For one application of probabilistic choice, compare [Brattka, Gherardi and Hölzl, proof of Theorem 10.1][bgh] and [Brattka, Hendtlass and Kreuzer, Lemma 7.12][bhk-threshold]. The latter treats the problem of choosing one of $`d`$ values when at most one is excluded; [their Theorem 5.2][bhk-parallel] relates countably many such choices to bounded diagonal noncomputability. See also [Higuchi and Kihara, Proposition 79][hk-parallel]. A nonreduction for one application does not by itself rule out a reduction using countably many applications.

For finite colorings and compactness on a fixed alphabet, compare [Cenzer and Hinman, Proposition 2.9 and the proof of Theorem 2.10][ch]. [Kihara, arXiv version, Proposition 4.2][kihara] uses an extra waiting label for finite choice with hidden exclusions. His Proposition 4.4 gives a related nonreduction for a larger alphabet, and Theorem 4.7 compares different alphabet sizes and numbers of exclusions. The arguments above also have to handle a countable product of closed path sets, a finite list of programs and the distinction between strict and weak measure bounds.

For the elimination of a finite list on a closed class, compare [Greenberg, Miller and Nies, Lemma 2.6 in the preprint][gmn]. Here the argument uses positive-measure cylinders so that restriction preserves the required row bounds after further extension.

### Compact advice at the endpoint

[Kihara, Proposition 5.1][kihara-prob] states an equivalence for rational error probabilities. Under the compact-advice definition in §5.1, one direction fails:

$$
\mathrm{Error}_{1/k}\not\leq_{\mathrm{LT}}\mathrm{ProbError}_{1/k}
\qquad (k\ge 2,\ k\ne 2^r\text{ for every }r\in\mathbb N).
$$

See [`CompactGame.error_third_not_le_probError`](Positive_Trees/CompactGame.lean#L115) for $`k=3`$ and [`CompactGame.error_not_le_probError`](Positive_Trees/CompactGame.lean#L109) for the general case. The reverse reduction holds, as proved below. The path-table threshold proofs above do not use Proposition 5.1.

**The game.** We specialize [Kihara’s bilayered Turing (LT) reduction game][kihara-game] to these two problems (Definitions 2.13–2.14 in the journal; 2.9–2.10 in the author’s version).

- Merlin chooses the secret forbidden label $`i<k`$ for [the finite choice problem in §4.1][kihara-error]. The public input is fixed. Arthur sees only the previous replies. He may stop with a label $`b<k`$, which must differ from $`i`$, or ask a query $`(e,n)`$.
- Nimue sees $`i`$, the whole history and the query. She supplies a compact set $`K\subseteq 2^{\mathbb N}`$ of fair-coin measure at least $`1-1/k`$ such that $`\varphi_e^x(n)`$ halts for every $`x\in K`$. Merlin may reply with **any** value $`\varphi_e^x(n)`$ for $`x\in K`$ ([`CompactGame.Legal`](Positive_Trees/CompactGame.lean#L24), [`CompactGame.Reply`](Positive_Trees/CompactGame.lean#L27)).
- Arthur and Nimue must play legally at each position reachable by legal replies. There must be no infinite legal play. This is [`CompactGame.Wins`](Positive_Trees/CompactGame.lean#L42): an illegal reply already loses for Merlin, and any legal sequence of replies can be played by Merlin since his strategy need not be computable. The rules impose no a priori bound on the number of rounds.

[`CompactGame.ErrorLTProbError`](Positive_Trees/CompactGame.lean#L50) requires Arthur’s strategy to be partial computable. The nonreduction holds even without this computability requirement, for every **evaluator**, that is, every interpretation $`E(e,n,x)`$ of oracle computations as partial functions. Thus it applies to the usual oracle programs without any assumption about their numbering.

**Intersection lemma.** For $`k\ge2`$ not a power of two, any $`k`$ compact sets of fair-coin measure at least $`1-1/k`$ have a common point ([`compact_advice_intersection`](Positive_Trees/CompactAdvice.lean#L31)). At depth $`n`$, the fraction of cylinders meeting a given set in positive measure is at least $`1-1/k`$. It is strictly larger, since a fraction with denominator $`2^n`$ cannot equal $`(k-1)/k`$ unless $`k`$ divides $`2^n`$. Each set therefore misses fewer than $`2^n/k`$ cylinders. Some length-$`n`$ cylinder meets every set. The words whose cylinders meet every set form an infinite binary tree, and every path belongs to all the sets by closedness.

**Common replies** ([`CompactGame.no_winning_pair`](Positive_Trees/CompactGame.lean#L96)). Start one play for each forbidden label. With identical public histories, Arthur cannot stop correctly in every play: his output would itself be forbidden in one. Thus a winning pair must ask the same query in all plays. Although Nimue’s advice may differ, the intersection lemma supplies a single oracle in all the advice sets. Its answer to the common query is legal in every play. Appending this reply preserves equality of the public histories. Iteration gives an infinite legal play, contradicting termination.

**Classification for every fixed error.** Fix $`0<\varepsilon<1`$. For an integer $`j\ge1`$ write $`F(j)`$ for $`1/j<\varepsilon`$, or equality with $`j`$ a power of two ([`CompactGame.Fits`](Positive_Trees/AdviceLabels.lean#L13)). Let $`r`$ be the least $`j\ge2`$ satisfying $`F(j)`$. For $`k\ge2`$ the two criteria are

$$
\begin{aligned}
\mathrm{Error}_{1/k}\leq_{\mathrm{LT}}\mathrm{ProbError}_{\varepsilon}
 &\iff F(k) \iff r\le k,\\
\mathrm{ProbError}_{\varepsilon}\leq_{\mathrm{LT}}\mathrm{Error}_{1/k}
 &\iff \neg F(k-1) \iff k\le r.
\end{aligned}
$$

Consequently $`r`$ is the unique alphabet size in this one-exclusion family giving equivalence ([`CompactGame.classification`](Positive_Trees/AdviceClassification.lean#L89), [`CompactGame.exists_unique_degree`](Positive_Trees/AdviceClassification.lean#L51)). At $`\varepsilon=1/k`$ with $`k`$ not a power of two, $`r=k+1`$; in particular $`1/3`$ gives four labels ([`CompactGame.reciprocal_succ`](Positive_Trees/AdviceClassification.lean#L68), [`CompactGame.third_equiv_four`](Positive_Trees/AdviceClassification.lean#L81)). This is a classification for fixed parameters, not an algorithm computing $`r`$ from a real name for $`\varepsilon`$.

**Formalizing both directions.** Use the same game as above with the measure bound $`1-\varepsilon`$. In the reverse direction Merlin supplies the public query and the secret compact set; each time Arthur consults finite error, Nimue forbids a label and Merlin returns any other label. Arthur must eventually output a value realized on the original compact set.

**Equivalence of the game representations.** In [`CompactGame.FrontWins`](Positive_Trees/AdviceStrategies.lean#L22) and [`CompactGame.BackWins`](Positive_Trees/AdviceStrategies.lean#L46), Nimue has one strategy on full histories. Arthur sees only the public input and the replies. Winning means playing legally at every reachable position, stopping only with a correct answer, and admitting no infinite legal play.

The alternative definitions [`CompactGame.ErrorToProb`](Positive_Trees/AdviceForward.lean#L20) and [`CompactGame.ProbToError`](Positive_Trees/AdviceGame.lean#L33) use well-founded trees of plays. For each legal initial input, including its secret part, an internal node specifies Nimue’s choice and has a child for every legal reply. Each leaf gives a correct answer. Arthur’s strategy is the same at all nodes with the same public input and reply history, even across different trees.

For **each fixed Arthur strategy** and any evaluator, the two formulations agree in both directions ([`CompactGame.front_wins_iff`](Positive_Trees/AdviceStrategies.lean#L185), [`CompactGame.back_wins_iff`](Positive_Trees/AdviceStrategies.lean#L254)). Given the trees, fix the choices at all their nodes in advance. Nimue selects the tree for the initial input and follows the replies from its root. Each legal reply enters the corresponding subtree, so induction gives legality and termination. Conversely, suppose a winning pair has no such tree for some legal initial input. A reachable history without a winning tree cannot end in a correct answer. At the query prescribed there, at least one legal reply must again lead to a history without a winning tree; otherwise the prescribed advice and the child trees give a tree at the current history. Iteration contradicts termination.

Requiring Arthur’s strategy to be partial computable therefore gives the same reductions ([`CompactGame.explicit_error_to_prob_iff`](Positive_Trees/AdviceStrategies.lean#L281), [`CompactGame.explicit_prob_to_error_iff`](Positive_Trees/AdviceStrategies.lean#L285)). At $`\varepsilon=1/k`$ the forward formulation agrees with the original game above ([`CompactGame.wins_iff_front_wins`](Positive_Trees/AdviceStrategies.lean#L290), [`CompactGame.errorLTProbError_iff`](Positive_Trees/AdviceStrategies.lean#L294)).

For the classification, [`CompactGame.oracleEval`](Positive_Trees/AdviceMachine.lean#L77) uses an explicit numbering: dovetail partial recursive tests of proposed output values on finite oracle prefixes, taking the first successful test in a fixed order. The finite simulation is primitive recursive and success persists on extensions ([`CompactGame.oracleSimulation`](Positive_Trees/AdviceMachine.lean#L80)). Every `Packet.Program ∅` (one variable oracle and no fixed auxiliary tapes) has a single index valid for all inputs and oracles ([`CompactGame.oracle_index`](Positive_Trees/AdviceMachine.lean#L137)). The two thresholds and the four-label example hold directly for the explicit games with this evaluator ([`CompactGame.explicit_classification`](Positive_Trees/AdviceStrategies.lean#L300), [`CompactGame.explicit_third_equiv_four`](Positive_Trees/AdviceStrategies.lean#L306)).

**Finite error from compact advice** ([`CompactGame.error_to_prob_iff`](Positive_Trees/AdviceForward.lean#L101)). Suppose $`F(k)`$. Choose $`n,b`$ with $`2^n\le kb`$ and $`0<b/2^n\le\varepsilon`$. At equality $`1/k=\varepsilon`$, take $`2^n=k`$ and $`b=1`$. With strict slack take $`b=\lfloor 2^n/k\rfloor+1`$ for sufficiently large $`n`$ ([`SharpExample.positive_parameters`](Positive_Trees/SharpExample.lean#L68)). The public query reads a length-$`n`$ word with integer code $`v<2^n`$ and returns $`\lfloor v/b\rfloor`$. For forbidden label $`i`$, Nimue excludes the cylinders with codes $`bi,\ldots,bi+b-1`$ taken modulo $`2^n`$. This excludes every word decoding to $`i`$ and possibly others, at a cost of at most $`b/2^n`$. The remaining set is compact ([`CompactGame.partition_query`](Positive_Trees/AdviceLabels.lean#L49)). If $`F(k)`$ fails, the common-reply argument applies: the union bound gives the intersection for $`k\varepsilon<1`$, and the intersection lemma handles the non-dyadic equality.

**Compact advice from finite error** ([`CompactGame.prob_to_error_iff`](Positive_Trees/AdviceClassification.lean#L14)). Put $`d=k-1`$. Suppose $`F(d)`$ fails. At stage $`n`$, list all subsets of the length-$`n`$ words of relative size strictly greater than $`1-1/d`$. One candidate consists entirely of words whose cylinders meet the secret compact set: the measure bound suffices, since equality in the count would require $`d\mid 2^n`$ when $`d\varepsilon=1`$.

While at least $`k`$ candidates remain, Arthur asks which of the first $`k`$ to delete. Nimue protects one valid candidate by forbidding its index if among those $`k`$, and any index otherwise. Merlin’s answer deletes one candidate. The final list has at most $`d`$ members, so the union of their complements misses a word. Arthur computes such a word and tries the finite simulation on it. Its cylinder meets the secret set, so a success gives a legal answer. On failure Arthur makes one query whose answer he ignores and advances to the next stage. Compactness gives a finite subcover by cylinders of success, hence a depth by which every selected word succeeds ([`CompactGame.prob_to_error`](Positive_Trees/AdviceSearch.lean#L125)).

If $`F(d)`$ holds, then $`d\ge2`$. Use the same public query with $`d`$ labels and one admissible private set per label, each excluding every oracle producing that label. The excluded sets need not be disjoint. No output is correct for all of them. Yet at any common history the $`d`$ private choices can forbid at most $`d`$ of the $`k`$ replies. Merlin can preserve a common history indefinitely, which is impossible ([`CompactGame.prob_not_to_error`](Positive_Trees/AdviceObstruction.lean#L61)).

**Measurable advice (informal).** If merely measurable advice is allowed, take $`2^r\ge k`$ and read independent $`r`$-bit blocks until the first value below $`k`$. This halts almost surely and gives each label probability $`1/k`$. The set on which the program halts and avoids the forbidden label is measurable of mass exactly $`1-1/k`$. Approximating that set from inside by compact sets need not preserve the exact bound.

For separators and the index sets of rows at the threshold, see [Separator degrees](DEGREES.md).

[ch]: https://people.clas.ufl.edu/cenzer/files/n79.pdf#page=9
[cr]: https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=117
[kihara]: https://arxiv.org/pdf/2106.03061v1#page=15
[bgh]: https://arxiv.org/pdf/1312.7305v3#page=27
[bhk-parallel]: https://arxiv.org/pdf/1501.00433v5#page=13
[bhk-threshold]: https://arxiv.org/pdf/1501.00433v5#page=19
[gmn]: https://arxiv.org/pdf/1912.03016v1#page=11
[simpson]: https://www.cambridge.org/core/books/abs/subsystems-of-second-order-arithmetic/recursive-comprehension/486C9DFE1F96A7C0BFAA72DFF0755EAC
[gmn-pa]: https://arxiv.org/pdf/1912.03016v1#page=22
[gr]: https://arxiv.org/html/2602.00940v2
[kihara-error]: https://www.math.mi.i.nagoya-u.ac.jp/~kihara/pdf/paper/LT-topologies.pdf#page=16
[kihara-prob]: https://www.math.mi.i.nagoya-u.ac.jp/~kihara/pdf/paper/LT-topologies.pdf#page=23
[kihara-game]: https://www.math.mi.i.nagoya-u.ac.jp/~kihara/pdf/paper/LT-topologies.pdf#page=8
[hk-parallel]: https://arxiv.org/pdf/1309.1937v1#page=30
[hk]: https://arxiv.org/pdf/1309.1937v1#page=28
[km]: https://arxiv.org/pdf/1503.08870v2#page=4
[pf-choice]: https://cronfa.swan.ac.uk/Record/cronfa36010/Download/0036010-08122017133427.pdf#page=22
[pf-flow]: https://cronfa.swan.ac.uk/Record/cronfa36010/Download/0036010-08122017133427.pdf#page=17
[pf-half]: https://cronfa.swan.ac.uk/Record/cronfa36010/Download/0036010-08122017133427.pdf#page=18
[bg]: https://arxiv.org/pdf/0905.4679v2#page=28
[bhk]: https://arxiv.org/pdf/1501.00433v5#page=15
[bhk-cylinder]: https://arxiv.org/pdf/1501.00433v5#page=18
[clwy-perfect]: https://arxiv.org/pdf/1808.06082v2#page=3
[ddhms]: https://arxiv.org/pdf/1212.0157v5#page=15
[ddhms-pa]: https://arxiv.org/pdf/1212.0157v5#page=17
[jockusch]: https://doi.org/10.1016/S0049-237X(08)70045-4
[bw-random]: https://arxiv.org/pdf/2104.12066v8#page=7
