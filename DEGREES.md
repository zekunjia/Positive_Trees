# Separator degrees at the uniform threshold

[Main statements and notation](README.md) · [Tree constructions](RESULTS.md) · [References](README.md#references)

A path table codes a path through each tree in a sequence. Here $`\varphi_e`$ is the partial computable function with index $`e`$. A diagonally noncomputable function $`f`$ satisfies $`f(e)\ne\varphi_e(e)`$ whenever the latter converges.

Fix $`d\ge 2`$ and let $`t_d=1-1/d`$. Write $`\mathrm{DNC}_d`$ for the class of diagonally noncomputable functions with values below $`d`$. A finite list of programs **covers** a sequence $`(T_i)`$ if for every path table $`Y`$ for the sequence, some listed program with sole oracle $`Y`$ computes a member of $`\mathrm{DNC}_d`$ ([`ComputesDNC`](Positive_Trees/DNCPrograms.lean#L12)). The program may depend on the table. No tree codes are given to the programs.

## Separators at the uniform threshold

Suppose $`(T_i)`$ is uniformly computable, $`\mu([T_i])\ge t_d`$ for all $`i`$, and a finite list covers the sequence. These hypotheses are possible only for $`d`$ a power of two. Put

$$
E=\lbrace i:\mu([T_i])=t_d\rbrace,\qquad F=\lbrace i:\mu([T_i])=1\rbrace.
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

**Uniform weak truth-table reduction.** Write $`A\le_{\mathrm{wtt}}X`$ if some total computable $`u`$ and partial computable Boolean function $`\Phi`$ satisfy $`\Phi(j,X\upharpoonright u(j))\downarrow=A(j)`$ for every $`j`$. Here $`X\upharpoonright n`$ is the word of the first $`n`$ bits of $`X`$. Mutual reducibility is denoted by $`\equiv_{\mathrm{wtt}}`$; its equivalence classes are **weak truth-table degrees** ([`BoundedUse.wtt`](Positive_Trees/BoundedUse.lean#L15), [`BoundedUse.SameWttDegree`](Positive_Trees/BoundedUse.lean#L18)). This formulation is equivalent to bounding the oracle use by a computable function: read the bounded prefix first, or simulate the decoder using just that prefix. A weak truth-table reduction is a Turing reduction ([`BoundedUse.wtt.to_computes`](Positive_Trees/BoundedUse.lean#L98)). Truth-table reducibility additionally requires totality on every oracle; see [Nies, Definitions 1.2.19–1.2.20, p. 14][nies].

For the fixed family and covering list, **one pair** $`(u,\Phi)`$ works for every separator of $`I`$ from $`F`$ ([`BoundedUse.uniformWtt`](Positive_Trees/BoundedUse.lean#L10), [`BoundedUse.uniform_support_separator`](Positive_Trees/WttSeparator.lean#L33)):

$$
\forall X\ \bigl(I\subseteq X\subseteq\mathbb N\setminus F \quad\Longrightarrow\quad
\forall j\ \Phi(j,X\upharpoonright u(j))\downarrow=K(j)\bigr).
$$

This includes all separators of $`E`$ from $`F`$ ([`BoundedUse.uniform_endpoint_separator`](Positive_Trees/WttSeparator.lean#L94)). Taking $`X=E`$ and $`X=\mathbb N\setminus F`$ gives

$$
K\le_{\mathrm{wtt}} E,\qquad F\equiv_{\mathrm{wtt}} K
$$

([`BoundedUse.endpoint_wtt`](Positive_Trees/WttSeparator.lean#L107), [`BoundedUse.full_rows_wtt`](Positive_Trees/WttDegrees.lean#L19)). Indeed complementation costs no extra queries, and nonfullness is computably enumerable, so for some computable $`g`$ we have $`F(i)=1-K(g(i))`$.

**Proof.** Induct on the length of the covering list. First suppose there is an array of supported prefixes, one of length $`n`$ in each of the first $`n`$ rows, such that some listed program fails to compute a member of $`\mathrm{DNC}_d`$ on every oracle extending the array. In Lean the failure is tested on oracles extending just the first $`n`$ paired bits of this square (`Sharp.raw`). This gives the same existence test: a failing prefix of paired bits fixes a failing square, and conversely, extend the supported rows to a larger square whose initial paired bits include every position of the original square. Fix this array independently of $`X`$. As in the [uniform proof](RESULTS.md#uniformly-computable-trees), extend those prefixes until all affected conditional measures are strictly above $`t_d`$. Restrict the rows and remove the failing program. None of the first $`n`$ rows can now be in the new saturation set, and the other rows are unchanged. Clearing the first $`n`$ bits of any original separator therefore gives a separator for the shorter instance. On a finite input word, clear just the available bits in these positions and use the decoder given by induction, with no increase in its use bound.

Otherwise no such array exists. Use the marks from the uniform proof. On input $`e`$, first compute a stage $`n=N(e)`$ at which every array has a mark. This search uses neither $`X`$ nor the row measures.

At time $`t`$ flag a word of length $`n`$ in a row if a bounded search has found an extension outside that tree. Use increasing search bounds so that flags persist and every missing extension is eventually detected. In each of the first $`n`$ rows allow any of the following sets of length-$`n`$ words:

- a set of size strictly greater than $`t_d2^n`$;
- a set of size exactly $`t_d2^n`$, provided the row has a flag and the set contains no flagged word.

Any $`d`$ allowed products intersect. Indeed, in a given row, if one factor has size strictly above the bound, the sum of the sizes of the $`d`$ complements is strictly below $`2^n`$. Otherwise the sum is $`2^n`$ but the complements all contain a common flagged word. As $`d\ge2`$, their union again has size less than $`2^n`$. Hence some mark occurs in every allowed product: otherwise take one product missing each mark. Finite search gives a common mark $`f(e,t)`$ computably in $`e,t`$ ([`Separator.choose_mark`](Positive_Trees/SeparatorSearch.lean#L91)).

For each $`i<n`$ in $`X`$, wait for one flag in row $`i`$. The row is not full, so a missing word exists. If necessary, extend that word to length at least $`n`$. Thus the wait ends at some $`X`$-computable time $`s(e)`$. For every $`t\ge s(e)`$, the product of the supported words is allowed: a row attaining equality belongs to $`I\subseteq X`$, and none of its supported words can be flagged.

At every such time the chosen mark occurs on some array of supported words. No such word is outside its tree. Thus $`f(e,t)\ne\varphi_e(e)`$ whenever the latter is defined: equality would force one listed program to give the forbidden value throughout the corresponding cylinder of tables, contrary to the case assumption.

Uniformly in $`j`$, form an index $`p(j)`$ of the ordinary program which on input $`x`$ waits for the first stage $`t`$ witnessing convergence of $`\varphi_j(j)`$ and then returns $`f(x,t)`$. Read $`u(j)=N(p(j))`$ bits of $`X`$ and perform the preceding wait for flags. If $`\varphi_j(j)`$ halts, its first halting stage must precede $`s(p(j))`$: a later stage or equality would give the forbidden agreement at $`p(j)`$. Bounded simulation through this wait therefore decides $`K(j)`$. The same diagonal argument gives the general late-agreement lemma [`late_hit`](Positive_Trees/Halting.lean#L89).

An invalid answer string may designate a full row, making the wait diverge. This argument does not give a truth-table reduction, which would require totality on all answer strings. Nor does the initial case distinction give a uniform procedure for obtaining the reduction from indices for the family and list.

## Degrees of the exact-measure set

Fix $`d=2^r\ge2`$. Among uniformly computable families with every row of measure at least $`t_d`$ and a finite covering list, **the possible degrees of $`E`$ are exactly the degrees of $`\Pi^0_2`$ sets computing $`K`$** ([`endpoint_degree_iff`](Positive_Trees/EndpointDegrees.lean#L112)). Here $`Z`$ is $`\Pi^0_2`$ if for some computable predicate $`R`$,

$$
i\in Z \iff \forall j\quad \exists s\quad R(i,j,s)
$$

([`IsPi02`](Positive_Trees/DegreeDefs.lean#L11)). The classification is up to Turing equivalence. Every such degree is realized by a family covered by a single program ([`realize_endpoint_degree`](Positive_Trees/EndpointDegrees.lean#L82)).

**Necessity.** We proved $`K\le_T E`$ above. The computable fractions $`a_{i,n}=|T_i\cap 2^n|/2^n`$ decrease to $`\mu([T_i])`$. Since the latter is at least $`t_d`$,

```math
i\in E \iff \forall k\quad \exists n\quad \bigl(a_{i,n}\lt t_d+1/(k+1)\bigr).
```

Thus $`E`$ is $`\Pi^0_2`$ ([`endpoint_rows_pi02`](Positive_Trees/EndpointComplexity.lean#L63)). This complexity bound needs neither a separator nor a covering list.

**Realization.** Take a $`\Pi^0_2`$ set $`Z`$ computing $`K`$ and a predicate $`R`$ as above. Interleave two sequences ([`assemble_rows`](Positive_Trees/EndpointJoin.lean#L52)).

- In row $`2e`$ use the [block tree](RESULTS.md#uniformly-computable-trees) that excludes the length-$`r`$ block labelled $`\varphi_e(e)`$ if this value exists and is below $`d`$. Denote this tree by $`C_e^r`$. Its measure is $`t_d`$ precisely when $`\varphi_e(e)`$ converges to a value below $`d`$ ([`block_measure`](Positive_Trees/EndpointBlocks.lean#L13)). Reading the first $`r`$ bits of each even row gives one extractor for all tables ([`even_extractor`](Positive_Trees/EvenExtractor.lean#L12)).
- In row $`2i+1`$ keep every path outside $`[0^r]`$. Inside this cylinder keep the all-zero path, and for each $`j`$ retain the cylinder $`[0^{r+j}1]`$ exactly when there is no $`s`$ with $`R(i,j,s)`$. At length $`n`$, reject a word if for some $`\langle j,s\rangle<n`$ the stage-$`n`$ approximation to $`R(i,j,s)`$ returns true and $`0^{r+j}1`$ is a prefix of the word. Rejection persists under extension. This defines a uniformly computable sequence of trees ([`code_endpoint_rows`](Positive_Trees/DegreeCoding.lean#L174)).

The cylinders in the odd-row construction partition $`[0^r]`$ except for the all-zero path, which has measure zero. Thus $`2i+1\in E`$ exactly when $`i\in Z`$. This gives $`Z\le_T E`$. Conversely the set of $`e`$ with $`2e\in E`$ is computably enumerable, hence computable from $`K`$ and therefore from $`Z`$. Together with the odd rows this gives $`E\le_T Z`$.

**Weak truth-table degrees.** Under the same hypotheses on $`d`$, the possible weak truth-table degrees of $`E`$ are exactly those of $`\Pi^0_2`$ sets $`Z`$ with $`K\le_{\mathrm{wtt}}Z`$ ([`BoundedUse.endpoint_wtt_degree_iff`](Positive_Trees/WttDegrees.lean#L68)). Again one program suffices for each realization ([`BoundedUse.realize_endpoint_wtt_degree`](Positive_Trees/WttDegrees.lean#L48)). Necessity follows from the uniform reduction and the complexity bound. In the same construction, the even component is computably enumerable and hence many-one reducible to $`K`$: membership is determined by one computably selected bit of $`K`$. Thus $`Z`$ computes both components with computably bounded use, and the odd component gives $`Z`$ back directly.

## Separators of a fixed family

Keep the family and covering list fixed, and put $`M=\{i:t_d<\mu([T_i])<1\}`$. The **Turing degrees of separators of $`E`$ from $`F`$** are exactly ([`separator_degree_iff`](Positive_Trees/SeparatorDegrees.lean#L167)):

| Intermediate rows | Degrees realized by separators |
| --- | --- |
| $`M`$ finite | Only $`0'`$ |
| $`M`$ infinite | Every degree at least $`0'`$, and no others |

If $`M`$ is finite, every separator differs from $`\mathbb N\setminus F`$ on only finitely many indices. Otherwise $`M`$ is infinite and computably enumerable relative to $`K`$: $`K`$ decides $`F`$ and can search for a failed requirement in the $`\Pi^0_2`$ definition of $`E`$. Select a strictly increasing $`K`$-computable sequence $`(m_j)`$ in $`M`$. To decide if an index is in its range and recover its position, search up to the first term at least that large.

Given $`Z\ge_T K`$, put $`X(m_j)=Z(j)`$ and use $`\mathbb N\setminus F`$ elsewhere. Only intermediate rows were changed, so $`X`$ is a separator. We have $`X\le_T Z`$ by construction. Conversely, $`X`$ computes $`K`$ by the separator theorem, hence computes $`(m_j)`$ and recovers $`Z`$. This is a classification for Turing degrees, not for weak truth-table degrees.

## Exact measure and finite saturation

Write $`\deg_T A`$ for the Turing degree of $`A`$. Fix $`d`$ a power of two, $`d\ge2`$. As the uniformly computable family varies subject to the lower bound $`t_d`$ and finite coverage, the possible pairs are exactly

$$
(\deg_T E,\deg_T I)=(\deg_T P,\deg_T(P\setminus B)),
\qquad P,B\in\Pi^0_2,\quad K\le_T P,\quad K\le_T P\setminus B.
$$

Here $`P`$ and $`B`$ denote sets of natural numbers, not tree principles. The second lower bound is on the **difference**, not on $`B`$. Every pair has a realization with just one extractor ([`joint_degree_iff`](Positive_Trees/JointDegrees.lean#L73), [`realize_joint_degrees`](Positive_Trees/JointDegrees.lean#L39)).

**Necessity.** In fact $`I=E\setminus B`$ for a $`\Pi^0_2`$ set $`B`$ even without coverage ([`saturatedRows`](Positive_Trees/SaturationComplexity.lean#L14), [`saturated_rows_diff_pi02`](Positive_Trees/SaturationComplexity.lean#L69)). Test for support of a word $`w`$ by waiting until a tree level gives an upper bound strictly below $`t_d`$ for the path mass outside $`[w]`$. On a row of exact mass $`t_d`$, this happens exactly when $`w`$ is supported. Let $`i\in B`$ if for every level $`n`$ some stage certifies more than $`t_d2^n`$ words of length $`n`$. Each finite-stage test is computable, and certification persists, so this is a $`\Pi^0_2`$ condition. On $`E`$ the count of supported words is at least $`t_d2^n`$, and each level is finite. Thus $`B`$ detects precisely the failure of saturation there. Outside $`E`$ the test need not be exact. Take $`P=E`$; under coverage both $`E`$ and $`I`$ compute $`K`$ since both separate $`I`$ from $`F`$ ([`saturated_rows_compute_halting`](Positive_Trees/JointDegrees.lean#L25)).

**Realization.** Write $`d=2^{r+1}`$ with $`r\ge0`$. Use the same block trees as before on the even rows. Their exact and saturated indices coincide: when one block is excluded, exactly $`d-1`$ cylinders of length $`r+1`$ remain, all full. These rows again supply a single extractor. On odd row $`2i+1`$ proceed as follows ([`code_joint_rows`](Positive_Trees/JointCoding.lean#L83)).

1. **Exact measure.** In $`[0^{r+2}]`$ use the preceding first-one construction for $`P`$, keeping the all-zero path. The surviving mass there is zero precisely when $`i\in P`$. Initially keep every path outside this cylinder.
2. **Saturation.** Choose computable bits $`b_i(m)`$, zero at every even position, with infinitely many ones exactly when $`i\in B`$. For a presentation $`i\in B\iff\forall j\,\exists s\,R(i,j,s)`$, at stage $`t`$ let $`k_i(t)`$ be the largest $`k\le t`$ such that every $`j<k`$ has a witness $`s<t`$ verified by the stage-$`t`$ approximation. Set $`b_i(2t+1)=1`$ just when $`k_i(t+1)>k_i(t)`$. This nondecreasing count is unbounded exactly on $`B`$.
3. For each $`m\ge0`$ omit the cylinder $`[0^r b_i(m)1\,0^m1]`$. The omitted cylinders are pairwise disjoint and avoid $`[0^{r+2}]`$. Their total measure is $`\sum_{m\ge0}2^{-(r+3+m)}=2^{-(r+2)}`$, independent of the bits. Hence the row has measure at least $`1-2^{-(r+1)}`$, with equality exactly on $`P`$. To test a finite word, apply the bounded first-one test and reject any word extending an omitted prefix. Only $`m`$ below the word length need be examined. Both rejections persist under extension.

Suppose $`i\in P`$. If $`i\notin B`$, take $`N`$ with $`b_i(m)=0`$ for every $`m\ge N`$. At level $`r+2+N`$ the cylinder $`[0^r01\,0^N]`$ contains only the path $`0^r01\,0^\omega`$ of the row. The reserved cylinder $`[0^{r+2}]`$ likewise contributes only one path. The earlier omissions are decided at this level, so every supported cylinder is full. Exact measure now gives saturation. If $`i\in B`$, every prefix of $`0^r01\,0^\omega`$ has both a retained and an omitted subcylinder, since both bits occur arbitrarily late. Thus at every level some supported cylinder is not full. This proves that the odd saturated indices code precisely $`P\setminus B`$.

For sets $`U,V`$ let $`U\oplus V`$ put $`U`$ on even positions and $`V`$ on odd positions. With $`E_0`$ the computably enumerable set of excluded-block indices, we obtain $`E=E_0\oplus P`$ and $`I=E_0\oplus(P\setminus B)`$. Since both odd components compute $`K`$, neither degree changes upon adjoining $`E_0`$.

**Degrees of $`I`$ alone.** These are exactly the Turing degrees of differences $`P\setminus B`$ of two $`\Pi^0_2`$ sets such that $`K\le_T P\setminus B`$ ([`saturated_degree_iff`](Positive_Trees/SaturatedDegrees.lean#L14)). To remove the requirement $`K\le_T P`$, replace $`P,B`$ by $`K\oplus P,\mathbb N\oplus B`$. The new difference is $`\varnothing\oplus(P\setminus B)`$ and has the original degree.

**A strict degree gap.** For every such $`d`$, there is a family covered by one program with

$$
\deg_T E=0',\qquad \deg_T I=0'',\qquad I\not\le_T E
$$

([`exact_first_saturated_second`](Positive_Trees/SaturatedDegrees.lean#L42)). Here $`0''`$ is the degree of $`K'`$, the halting problem relative to $`K`$. Take $`P=K\oplus\mathbb N`$ and $`B=\mathbb N\oplus\overline{K'}`$. Then $`P\setminus B=\varnothing\oplus K'`$.

For clarity, Lean uses the following presentation of the Turing jump $`X'`$ ([`oracleJump`](Positive_Trees/OracleJump.lean#L48)). An index $`e`$ belongs to $`X'`$ if for some $`n`$ the ordinary program $`e`$ returns zero on the pair consisting of $`e`$ and the code of $`X\upharpoonright n`$. This is computably enumerable in $`X`$ ([`jump_ce`](Positive_Trees/OracleJump.lean#L110)). Conversely, every domain computably enumerable in $`X`$ many-one reduces to this set: a halting oracle computation has a finite witnessing prefix, and the input can be built into its test ([`jump_complete`](Positive_Trees/OracleJump.lean#L99)). Thus this gives the usual jump degree; $`X<_T X'`$ ([`jump_computes`](Positive_Trees/OracleJump.lean#L83), [`not_computes_jump`](Positive_Trees/OracleJump.lean#L57); compare [Nies, Propositions 1.2.11–1.2.12, p. 11][nies]).

Both $`K`$ and $`\overline{K'}`$ are $`\Pi^0_2`$ ([`halting_pi02`](Positive_Trees/JumpComplexity.lean#L20), [`jump_complement_pi02`](Positive_Trees/JumpComplexity.lean#L55)). For the latter, approximate $`K`$ by bounded simulation. For every prefix length, test time bound and starting stage, some approximation at or after that stage must fail to witness acceptance within that bound. This is equivalent to nonmembership because every fixed prefix eventually stabilizes.

## Joint degrees and independence

The same classification holds for **weak truth-table degrees**. Use weak truth-table equivalence for each component and weak truth-table reducibility for both lower bounds. The odd components directly recover $`P`$ and $`P\setminus B`$. In the other direction the computably enumerable even component reduces to $`K`$ by one computably chosen query. Each odd component separately weak truth-table computes $`K`$, so adjoining the even component preserves both degrees ([`BoundedUse.saturated_rows_wtt`](Positive_Trees/WttJoint.lean#L13), [`BoundedUse.joint_wtt_degree_iff`](Positive_Trees/WttJoint.lean#L67), [`BoundedUse.realize_joint_wtt_degrees`](Positive_Trees/WttJoint.lean#L27)). For $`I`$ alone only $`K\le_{\mathrm{wtt}}P\setminus B`$ is needed: the padding by $`K`$ and $`\mathbb N`$ above works with bounded use ([`BoundedUse.saturated_wtt_degree_iff`](Positive_Trees/WttJoint.lean#L106)).

For **Turing degrees**, any two degrees of $`\Pi^0_2`$ sets computing $`K`$ can be prescribed independently ([`Independence.realize_independent_degrees`](Positive_Trees/Independence.lean#L68)). Indeed, given such sets $`A,C`$, take $`P=A\oplus\mathbb N`$ and $`B=\mathbb N\oplus C`$. Then $`P\setminus B=\varnothing\oplus\overline C`$, of degree $`\deg_T C`$. In particular, the reverse strict pair $`(0'',0')`$ occurs with one extractor ([`Independence.exact_second_saturated_first`](Positive_Trees/Independence.lean#L84)).

| Fixed Turing degree of $`E`$ | Possible Turing degrees of $`I`$ |
| --- | --- |
| $`0'`$ | Exactly those of $`\Pi^0_2`$ sets computing $`K`$ ([`Independence.exact_first_saturated_degree_iff`](Positive_Trees/Independence.lean#L102)) |
| $`0''`$ | All degrees of differences of two $`\Pi^0_2`$ sets, provided the difference computes $`K`$ ([`Independence.exact_second_saturated_degree_iff`](Positive_Trees/Independence.lean#L123)) |

In the first case $`\overline E`$ is computable in $`K`$, hence $`\Pi^0_2`$, and $`\overline I=\overline E\cup B`$. For the second, every $`\Pi^0_2`$ set is computable in $`K'`$ ([`pi02_le_jump`](Positive_Trees/JumpBounds.lean#L54)). Replace $`P,B`$ by $`\overline{K'}\oplus P,\mathbb N\oplus B`$. The first set has degree $`0''`$ and the difference retains its old degree.

## Spectra of saturated-row separators

Fix the covered family at the uniform threshold as above. Put $`N=\mathbb N\setminus F`$ and $`D=N\setminus I`$. Call these last positions **free**: the value of a separator there is unrestricted. The Turing **spectrum**, meaning the set of degrees of all the indicated separators, is

$$
\lbrace \deg_T X:I\subseteq X\subseteq N\rbrace
=\lbrace \deg_T(K\oplus Y):Y\subseteq D\rbrace.
$$

Indeed, $`X`$ computes $`K`$ and hence $`N`$, so it computes $`Y=N\setminus X`$. Conversely $`N\setminus Y`$ is a separator for every $`Y\subseteq D`$, and $`K\oplus Y`$ computes it ([`sepSpectrum`](Positive_Trees/Spectrum.lean#L12), [`profile`](Positive_Trees/Spectrum.lean#L17), [`fixed_profile`](Positive_Trees/Profile.lean#L39)). If $`D`$ is finite, the only degree is $`0'`$ ([`finite_free_spectrum`](Positive_Trees/ProfileBounds.lean#L85)).

**Which spectra occur?** For each $`d=2^r\ge2`$ the possibilities are exactly the right-hand sides above with a $`\Pi^0_2`$ parameter in place of $`D`$ ([`profile_exists`](Positive_Trees/ProfileBounds.lean#L31), [`realize_profile`](Positive_Trees/Profile.lean#L115)). The parameter need not equal $`D`$, but it can be chosen infinite exactly when $`D`$ is infinite.

- If $`M=N\setminus E`$ is infinite, separators containing $`E`$ already give the full cone of degrees at least $`0'`$, so use $`\mathbb N`$ as parameter. Otherwise $`D=M\cup(E\cap B)`$ is a finite variant of a $`\Pi^0_2`$ set.
- Conversely, for any $`\Pi^0_2`$ set $`H`$, take $`P=\mathbb N`$ and $`B=H`$ in the row coding lemma ([`code_joint_rows`](Positive_Trees/JointCoding.lean#L83)). This lemma requires only the two $`\Pi^0_2`$ presentations, not the hypothesis $`K\le_T P`$ of the joint degree classification. All rows have measure $`t_d`$ or one, and the free positions are precisely $`2j+1`$ for $`j\in H`$. The odd-position map preserves the degrees of subsets. One extractor suffices.

## The least spectrum with infinitely many free positions

If $`D`$ is infinite the spectrum always contains

$$
\lbrace 0'\rbrace\ \cup\ \lbrace \mathbf a:\mathbf a\ge_T 0''\rbrace.
$$

The degree $`0'`$ is witnessed by $`N`$. For the rest, use the infinite $`\Pi^0_2`$ parameter $`H`$ above. More generally, let $`H`$ be any infinite set computable from $`K'`$. Given $`A\ge_T K'`$, we seek $`Y\subseteq H`$ with $`K\oplus Y\equiv_T A`$ ([`infinite_profile`](Positive_Trees/InfiniteProfile.lean#L195), [`infinite_free_spectrum`](Positive_Trees/InfiniteProfile.lean#L236)).

Choose a $`K'`$-computable bound $`b(n)`$ by asking $`K'`$ whether $`n`$ enters a fixed $`K`$-computable enumeration of $`K'`$. If so, take a witnessing stage, otherwise zero. Start at $`y_0=0`$. Choose $`y_{n+1}`$ to be the first or second member of $`H`$ strictly above $`y_n+b(n)`$, according as $`A(n)`$ is zero or one. The range $`Y`$ of the positive-index terms is computable in $`A`$ by strict increase. Conversely, $`K\oplus Y`$ recovers the sequence, hence $`K'`$ by checking for entry of $`n`$ by stage $`y_{n+1}`$. This recovers $`H`$ and $`b`$, so the first-versus-second choice recovers $`A`$.

**Sharpness.** For any $`\Sigma^0_2`$ set $`Z`$ (the complement of a $`\Pi^0_2`$ set) computing $`K`$, one can realize precisely

$$
\lbrace 0'\rbrace\ \cup\ \lbrace \mathbf a:\mathbf a\ge_T\deg_T Z\rbrace
$$

with infinitely many free positions, one extractor, and $`E=N`$. Thus the same family has only the degree $`0'`$ for exact/full separators. Taking $`Z=K'`$ attains the stated minimum ([`Flexible.realize_gap`](Positive_Trees/Gap.lean#L71), [`Flexible.second_jump_gap`](Positive_Trees/Gap.lean#L114)).

In the Lean namespace `Flexible`, the parameter $`H`$ is a $`\Pi^0_2`$ graph computable from $`Z`$, with one entry per input. Every infinite subset of $`H`$ computes $`Z`$ ([`Flexible.introreducible_graph`](Positive_Trees/Introreducible.lean#L235)). Write $`i\in Z\iff\exists j\,R(i,j)`$ with $`R`$ decidable in $`K`$. The entry at $`n`$ records, for each $`i<n`$, zero if $`i\notin Z`$ and otherwise one plus the least witness $`j`$. Since $`Z`$ computes $`K`$, it can supply these records. A positive entry is checked by testing the witness and all smaller candidates with $`K`$; a zero requires $`\forall j\,\neg R(i,j)`$. The finite record therefore has a uniform $`\Pi^0_1(K)`$ test, so the graph is $`\Pi^0_2`$. Every infinite subset contains entries of unbounded length and hence recovers every bit of $`Z`$. Thus $`H`$ is **introreducible**: every infinite subset computes $`H`$. For the classical initial-segment construction and the related use of settling times, see [Greenberg, Harrison-Trainor, Patey and Turetsky, §1][ghpt].

Finite subsets contribute just $`0'`$ after adjoining $`K`$. For $`A\ge_T Z`$, keep the graph entry at $`2i+A(i)`$ for every $`i`$. This subset is computable from $`A`$; searching for its entry at either $`2i`$ or $`2i+1`$ recovers each bit of $`A`$.

## When bounded use suffices

Fix the family again. For **any** $`I\subseteq L\subseteq N`$, including $`L=E`$ and $`L=I`$, the weak truth-table degrees of separators $`L\subseteq X\subseteq N`$ form the full cone above the weak truth-table degree of $`K`$ (including its base) **if and only if** there is an infinite $`W\subseteq N\setminus L`$ such that

- $`W\le_{\mathrm{wtt}}K`$; and
- some total computable $`b`$ bounds its increasing enumeration: $`w_n<b(n)`$ for all $`n`$, starting at $`n=0`$.

See [`BoundedUse.FullCone`](Positive_Trees/CodingSlots.lean#L11), [`BoundedUse.Slots`](Positive_Trees/CodingSlots.lean#L17) and [`BoundedUse.separator_cone_iff`](Positive_Trees/SeparatorCone.lean#L46). The definition of full coverage asks that all degrees in the cone occur. No lower or incomparable degree occurs by the uniform separator reduction. This criterion does not classify the individual degrees when the cone is not full. To see why the choice of $`L`$ matters, take $`L=N`$. The only separator is $`N`$ itself, even when $`N\setminus E`$ is infinite.

**Coding.** Given $`K\le_{\mathrm{wtt}}A`$, put $`X(w_n)=A(n)`$ and use $`N`$ elsewhere. Both $`W`$ and $`N`$ are weak truth-table reducible to $`K`$. The bits of $`W`$ through position $`i`$ determine membership and rank at $`i`$, so $`X\le_{\mathrm{wtt}}A`$. Conversely $`X`$ weak truth-table computes $`K`$, hence $`W`$. The first $`b(n)`$ bits of $`W`$ locate $`w_n`$, giving $`A\le_{\mathrm{wtt}}X`$ ([`BoundedUse.Slots.fullCone`](Positive_Trees/SlotCoding.lean#L106)).

**Necessity.** Consider the parameters $`Y`$ for which $`K\oplus Y`$ has the weak truth-table degree of some separator. For a fixed pair of partial decoders and computable uses, require the first decoder to produce a separator from $`K\oplus Y`$ and the second to recover the odd bits $`Y`$ from the separator. This defines a closed set. For each output coordinate, success depends on only finitely many input bits: even divergence on a given finite prefix is the same throughout its cylinder. For reverse decoding, only finitely many output bits of the first decoder are needed.

These countably many closed sets cover the successful parameters. A set is **meagre** if it is contained in a countable union of sets whose closures have empty interior. If the successful parameters are not meagre, one closed set contains a cylinder $`[\sigma]`$. Full coverage implies this by the Baire category theorem, since then every $`Y`$ succeeds ([`BoundedUse.cylinder_pair`](Positive_Trees/DecoderCylinder.lean#L79)).

Let $`W`$ contain precisely the output coordinates of the first decoder that vary on this cylinder. These are free positions. To decide variation at $`i`$, try all tails of length equal to the computable use at $`i`$, extending each by zeros. All simulations halt on this cylinder; each uses at most that many bits of $`K`$ ([`BoundedUse.variation_wtt`](Positive_Trees/Variation.lean#L114)).

For any $`k`$, consider $`2^{k+1}`$ tails given by all words of length $`k+1`$ followed by zeros. The reverse uses for the corresponding $`k+1`$ odd coordinates give a computable length $`u(k)`$ at which all output prefixes are distinct. At most $`2^k`$ choices are possible below $`k`$, so some output bit in $`[k,u(k))`$ varies. Iterating $`u`$ from zero yields the required computable bound ([`BoundedUse.FullCone.slots`](Positive_Trees/SeparatorCone.lean#L37), [`BoundedUse.variable_bound`](Positive_Trees/VariableBits.lean#L73)). Thus if no such $`W`$ exists, the successful parameters are meagre ([`BoundedUse.meagre_parameters`](Positive_Trees/SeparatorCone.lean#L19)).

**Infinite intermediate rows need not suffice.** For each $`d=2^r\ge2`$ there is a family with one extractor for which exact/full separators realize the full Turing cone but not the full weak truth-table cone ([`BoundedUse.sparse_rows`](Positive_Trees/SparseRows.lean#L181), [`BoundedUse.turing_not_wtt_cone`](Positive_Trees/SeparatorCone.lean#L63)). Let $`s(n)`$ be the least stage by which the approximation to $`K`$ is correct through input $`n`$. The intermediate indices are exactly $`2\langle n,s(n)\rangle+1`$. The function $`s`$ is nondecreasing, and Lean’s `Nat.pair` is strictly increasing in each coordinate and dominates both. Hence the displayed indices increase strictly. The $`n`$th element of any infinite subset is at least the $`n`$th displayed index, hence at least $`s(n)`$. A computable upper bound would decide $`K`$ by bounded simulation.

## Which reals can separators compute?

Here $`L\subseteq N\subseteq\mathbb N`$ are **arbitrary**. No computability or covering assumption is imposed. Let $`D=N\setminus L`$ be the free positions and put

$$
R_{L,N}=\lbrace Y\in 2^{\mathbb N}:\exists X\ (L\subseteq X\subseteq N\ \land\ Y\le_{\mathrm{wtt}}X)\rbrace.
$$

This asks only what a separator can compute, not whether it has a prescribed degree. Call an infinite set **hyperimmune** if no total computable function bounds its increasing enumeration. An infinite subset has its $`n`$th element at least as large as the $`n`$th element of the original set, counting from zero. Thus $`D`$ contains an infinite subset with computably bounded enumeration exactly when $`D`$ is infinite and not hyperimmune.

**Dichotomy** ([`BoundedUse.wttOutputs`](Positive_Trees/SeparatorOutputs.lean#L11), [`BoundedUse.HasBoundedSubset`](Positive_Trees/SeparatorOutputs.lean#L16), [`BoundedUse.wttOutputs_dichotomy`](Positive_Trees/OutputDichotomy.lean#L27)).

- If $`D`$ is finite or hyperimmune, $`R_{L,N}`$ has fair-coin measure zero, is meagre and has Hausdorff dimension zero in the usual Cantor metric ([`BoundedUse.wttOutputs_dimH_zero`](Positive_Trees/OutputDimension.lean#L80)).
- Otherwise $`R_{L,N}=2^{\mathbb N}`$. In fact **one total truth-table procedure** maps the separators onto Cantor space: there are total computable $`u,f`$ such that for every $`Y`$ some separator $`X`$ satisfies $`f(j,X\upharpoonright u(j))=Y(j)`$ for all $`j`$ ([`BoundedUse.UniformTruthTable`](Positive_Trees/SeparatorOutputs.lean#L22), [`BoundedUse.UniformTruthTable.outputs`](Positive_Trees/OutputDichotomy.lean#L14), [`BoundedUse.wttOutputs_eq_univ_iff`](Positive_Trees/OutputDichotomy.lean#L37)).

Unlike the [degree criterion](#when-bounded-use-suffices), this requires no reduction of the coding positions to $`K`$. The decoder is uniform for the fixed interval. There is no assertion that $`Y`$ computes a suitable $`X`$.

**Proof for finite or hyperimmune free positions.** A bitwise reduction yields a partial computable decoder for the first $`n`$ output bits with a computable use $`u(n)`$: sum the uses of the first $`n`$ computations and simulate each on the prefix it needs ([`BoundedUse.prefix_decoder`](Positive_Trees/BoundedUse.lean#L53)). Fix one such pair of decoder and use. Let $`C`$ be the set of its outputs on separators for which it correctly decodes every prefix ([`BoundedUse.decoderRange`](Positive_Trees/SeparatorOutputs.lean#L30)).

Put $`r(n)=\#(D\cap[0,u(n)))`$. Only $`r(n)`$ input bits are free. For each of the at most $`2^{r(n)}`$ input prefixes the decoder gives at most one output prefix of length $`n`$, even if it is partial. The resulting finite union of cylinders is closed, so it covers the closure of $`C`$ ([`BoundedUse.decoderRange_cover`](Positive_Trees/OutputMeasure.lean#L24)). Therefore ([`BoundedUse.decoderRange_bound`](Positive_Trees/OutputMeasure.lean#L59))

$$
\mu(\overline C)\le 2^{r(n)-n}.
$$

If $`\mu(\overline C)>2^{-c}`$ for some $`c\in\mathbb N`$, then $`r(k+c)>k`$ for every $`k`$. Thus $`D`$ is infinite and its $`k`$th element is less than $`u(k+c)`$, a computable bound. This contradicts the hypothesis. Hence $`\overline C`$ is null and has empty interior, since every nonempty open set contains a cylinder of positive measure. There are only countably many decoder and use pairs. Their closed null sets cover $`R_{L,N}`$, proving nullity and meagreness ([`BoundedUse.wttOutputs_null_meagre`](Positive_Trees/SparseNull.lean#L57)).

**Hausdorff dimension.** Give distinct reals distance $`2^{-i}`$ if they first differ at position $`i`$, starting at zero. A length-$`n`$ cylinder has diameter $`2^{-n}`$. The Hausdorff $`s`$-measure is the limit, as $`\delta\downarrow0`$, of the infimum of $`\sum_i(\mathrm{diam}\,U_i)^s`$ over countable covers by sets of diameter at most $`\delta`$. The Hausdorff dimension is the infimum of the positive $`s`$ for which this measure is zero.

Fix $`s>0`$ and choose an integer $`m`$ with $`ms>1`$. For every $`c\in\mathbb N`$ there exists $`j`$ with $`r(mj+c)\le j`$, since otherwise $`j\mapsto u(mj+c)`$ would bound the increasing enumeration of $`D`$. At depth $`n=mj+c`$ the cover of $`\overline C`$ above has diameter at most $`2^{-c}`$ for each member and total $`s`$-cost at most

$$
2^j 2^{-s(mj+c)}\le 2^{-sc}.
$$

Thus $`\overline C`$ has Hausdorff dimension zero ([`BoundedUse.decoderRange_dimH_zero`](Positive_Trees/OutputDimension.lean#L44)). Lean uses only the bound by one, since finiteness of Hausdorff $`s`$-measure for every $`s>0`$ already suffices. Taking the countable union gives the assertion for $`R_{L,N}`$, not for its closure: the computable reals alone are dense and are all outputs.

**Proof of the surjective case.** Let $`w_0<w_1<\cdots`$ be free positions with $`w_k<b(k)`$ for a total computable function $`b`$. Put $`a_0=0`$ and $`a_{j+1}=b(a_j)`$. The intervals $`[a_j,a_{j+1})`$ are nonempty because each contains $`w_{a_j}\ge a_j`$. Given $`Y`$, start with $`X=L`$. In each interval set the bit at $`w_{a_j}`$ so that the number of ones in that interval has parity $`Y(j)`$. This preserves $`L\subseteq X\subseteq N`$. Reading parity uses only the first $`a_{j+1}`$ bits and never requires locating the chosen position ([`BoundedUse.HasBoundedSubset.parity`](Positive_Trees/BlockParity.lean#L57)).

**Application to the sparse family.** For each $`d=2^r\ge2`$ the [sparse example](#when-bounded-use-suffices) has one extractor and infinitely many intermediate rows. Its exact/full separators realize precisely the Turing degrees at least $`0'`$, yet $`R_{E,N}`$ is null and meagre ([`BoundedUse.sparse_separator_outputs`](Positive_Trees/SparseOutputs.lean#L22)). The free positions are precisely the intermediate rows, a hyperimmune set by [`BoundedUse.sparse_rows`](Positive_Trees/SparseRows.lean#L181). Thus the same $`R_{E,N}`$ has Hausdorff dimension zero. The joint statement for this one family is [`BoundedUse.sparse_example`](Positive_Trees/Consequences.lean#L94). The remaining parameters form a set of measure one that is also **comeagre** (its complement is meagre). For every such $`Y`$, no exact/full separator weak truth-table computes $`Y`$. In particular, none has the weak truth-table degree of $`K\oplus Y`$, since the odd bits recover $`Y`$ ([`BoundedUse.parameters_subset_outputs`](Positive_Trees/SparseOutputs.lean#L13)). The measure, category and dimension statements concern reals $`Y`$, not a measure on degrees.

**Relation to earlier results.** A nonempty closed class is *computably perfect* if there are computable, strictly increasing levels $`a_j`$ such that every prefix of a member at level $`a_j`$ has at least two extensions at level $`a_{j+1}`$ that extend to members. For our interval, the branching levels are precisely $`D`$. A computably perfect subclass therefore requires a free position in every block $`[a_j,a_{j+1})`$, which bounds the increasing enumeration of $`D`$. Conversely, the blocks in the parity proof witness computable perfection of the whole interval. Compare [Binns, Theorem 2.9(3) and (5), pp. 298–299][binns-hi] and the separating class in [Binns–Kjos-Hanssen, proof of Theorem 5.8][bk-trees].

A class is **effectively closed** ($`\Pi^0_1`$) if its complement is a computably enumerable union of cylinders. For such classes, [Binns, Definition 2.1 and Theorem 2.13][binns-complex] characterizes weak truth-table coverage of Cantor space by the existence of a computably perfect $`\Pi^0_1`$ subclass. See also [Hertling, Theorem 3 and Corollary 4][hertling] for a surjection defined on part of an effectively closed class. In particular, Binns’s theorem already characterizes coverage for intervals where $`L`$ and $`\mathbb N\setminus N`$ are computably enumerable. For arbitrary $`L,N`$, the independence of the free bits allows the total parity decoder above.

For closed classes without an effectiveness assumption, [Higuchi–Kihara, Definition 1 and Theorem 43][hk-esmz] characterize absence of a computably perfect subset by *effective strong measure zero*: for every computable sequence of lengths one can cover the class by cylinders of those lengths, one per term, without requiring the cylinders to be computably chosen. Their [Corollary 45][hk-esmz] relates this to failure of weak truth-table coverage in the effectively closed case.

**Deduction from effective strong measure zero.** In the finite or hyperimmune case, fix a prefix decoder as above. For any computable sequence of lengths $`n_i`$, cover the separator interval by cylinders of lengths $`u(n_i)`$ as in Theorem 43. Keep a finite subcover by compactness. On each retained cylinder, the decoder’s outputs, if any, share their first $`n_i`$ bits. The resulting finite union of output cylinders is closed, so it covers $`\overline C`$. Taking $`n_i=c+i`$ bounds the total $`s`$-cost by $`2^{-sc}/(1-2^{-s})`$ for every $`s>0`$. This also gives the dimension and nullity conclusions, and each closed null set is nowhere dense. The Lean proof uses the direct count of free bits instead.

## Related results

For the complexity of measure comparisons without the covering hypothesis, see [Cenzer and Remmel, Theorem 9.5.1][cr-index], which attributes the result to [their work on index sets in computable analysis][cr-analysis]. For a fixed computable $`0<q<1`$, the index sets for effectively closed classes of measure $`<q`$ and $`\le q`$ are respectively $`\Sigma^0_1`$-complete and $`\Pi^0_2`$-complete. Here the lower bound turns the second comparison into equality. The degree classification also requires a reduction from $`K`$ for **every** covered family and a realization that preserves coverage.

[Cholak, Downey, Greenberg and Turetsky][cdgt] study degrees in separating classes for disjoint computably enumerable sets. Here $`F`$ is co-computably enumerable and has degree $`0'`$, so it cannot also be computably enumerable.

For a computably enumerable set $`Y`$, Arslanov’s completeness criterion in its weak truth-table form says that $`K\le_{\mathrm{wtt}}Y`$ if and only if some diagonally noncomputable function is weak truth-table reducible to $`Y`$ [Nies, Theorem 4.1.11(ii), p. 148][nies-dnc]. For the Turing version in terms of fixed points see [Terwijn, Theorem 4.1][terwijn]. In the separator theorem the covering programs act on path tables, not on separators. The separator need not be computably enumerable, and a single reduction works for all separators of $`I`$ from $`F`$ for each fixed covered family.

[nies]: https://doi.org/10.1093/acprof:oso/9780199230761.003.0001
[nies-dnc]: https://doi.org/10.1093/acprof:oso/9780199230761.003.0004
[cr-index]: https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=270
[cr-analysis]: https://doi.org/10.1016/S0304-3975(98)00286-2
[cdgt]: https://arxiv.org/pdf/2008.10127v1#page=2
[terwijn]: https://arxiv.org/pdf/1803.10843v1#page=4
[ghpt]: https://www.ams.org/tran/2021-374-11/S0002-9947-2021-08468-8/S0002-9947-2021-08468-8.pdf#page=1
[binns-hi]: https://projecteuclid.org/journals/notre-dame-journal-of-formal-logic/volume-48/issue-2/Hyperimmunity-in-2sp-%E2%84%95/10.1305/ndjfl/1179323269.pdf#page=6
[binns-complex]: https://math.dartmouth.edu/~frg/branch-preprint.pdf#page=5
[bk-trees]: https://math.hawaii.edu/wordpress/bjoern/wp-content/uploads/sites/2/2009/05/BinnsWithHyperlinks.pdf#page=14
[hertling]: https://www.jucs.org/jucs_3_11/surjective_functions_on_cmputably/Hertling_P_1.pdf#page=3
[hk-esmz]: https://www.math.cm.is.nagoya-u.ac.jp/~kihara/pdf/paper/ESMZ.pdf#page=18
