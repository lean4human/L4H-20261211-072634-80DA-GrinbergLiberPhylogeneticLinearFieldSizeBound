# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the leaf-count field-size bound suffice for concave phylogenetic maximizers?

## Original statement

    Let $T=(V,E)$ be a finite rooted tree with root $r$, and let $X$ be any subset of its leaves. For each edge $e\in E$, let $X(e)$ be the set of leaves in $X$ whose path from $r$ traverses $e$. Let $\Gamma$ be a totally ordered abelian group, and let each edge carry a discretely concave function $\phi_e\colon\{0,\ldots,|X(e)|\}\to\Gamma$. For every $Y\subseteq X$ define
    $$\Psi_\phi(Y)=\sum_{e\in E}\phi_e(|Y\cap X(e)|).$$
    Set $n=|X|$. Is it true that, for every such choice of data and every field $F$ with $|F|\ge n$, there exists a single matrix $A$ over $F$ with $n$ rows and columns labeled by $X$ such that, for every $Y\subseteq X$ and $k=|Y|$,
    $$\det A_{[k],Y}\ne 0\quad\Longleftrightarrow\quad
    \bigl(\forall Z\subseteq X,\ |Z|=k\Longrightarrow\Psi_\phi(Y)\ge\Psi_\phi(Z)\bigr).$$
    Here $A_{[k],Y}$ uses the first $k$ rows and precisely the columns labeled by $Y$.

## Source or original work

    Darij Grinberg and Benjamin Liber, Positive Greedoids from Concave Phylogenetic Functions, Section Six, page 32, the paragraph immediately preceding Question Six dot Two, with the setup and Theorem One dot One on pages 3–4.

## Definitions and assumptions

    The order on $\Gamma$ respects addition. Discrete concavity means
    $$\phi_e(j-1)-\phi_e(j)\le\phi_e(j)-\phi_e(j+1)\qquad(1\le j<|X(e)|).$$
    The size of the field is its cardinality, so fields of arbitrary characteristic, including finite fields, are allowed. Any ordering of the columns is sufficient for testing whether a determinant vanishes. The requirement includes all ties at every cardinality and the empty minor, whose determinant is one.
    
    An equivalent description of the edge data is a finite indexed laminar family of subsets $D_e\subseteq X$: for every pair of indices $e,f$, either $D_e\subseteq D_f$, $D_f\subseteq D_e$, or $D_e\cap D_f=\varnothing$. Repeated and empty descendant sets are allowed. Every rooted tree gives such a family. Conversely, the inclusion hierarchy of the distinct nonempty sets, with the whole ground set and singletons adjoined, gives a rooted tree. Repeated sets are realized by chains of edges, empty sets by branches without selected leaves, and extra edges can carry the zero function. Thus the same class of scores is obtained by summing over this indexed family. The Lean proposition uses that representation and expresses a nonzero square minor as linear independence of its columns restricted to the first $k$ rows.
