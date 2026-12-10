# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Olairez Question 6.1 on counting lattice points in the dihedral permutohedron

## Original statement

    Olairez asks, “Can we describe the number of lattice points or the Ehrhart polynomial of the dihedral permutohedron?” Give the lattice-point count uniformly for the source hull in every nonnegative integral dilation.
    
    Set $B=nk$, $S=n(n+1)/2$ and $T=n(n-1)/2$. At prefix length $i$, let $D_i(s,r,a,p)$ count prefixes with coordinate sum $s$, weighted residue $r$ modulo $n$, absolute sum $a$, and $p$ positive coordinates. Initialize $D_0(0,0,0,0)=1$ and all other initial entries to zero. For each $0\le i<n$, start the next row at zero. For each nonzero entry and each integer $v$ with $|v|\le B-a$, add the old entry to the new state
    $$
    (s,r,a,p)\longmapsto
    (s+v,\ r+iv\bmod n,\ a+|v|,\ p+\mathbf 1_{v>0}).
    $$
    Use residues $0,\ldots,n-1$ for the weights $i$. Define the terminal sum by
    $$
    E(n,k)=
    \sum_{\substack{t\in\mathbb Z,\ |t|\le k\\
    a,p\in\mathbb Z_{\ge 0},\ a\le B,\ p\le n\\ B+2p<a+n}}
    D_n\bigl(nt,\ Tt-kS\bmod n,\ a,\ p\bigr).
    $$
    Prove that $(kQ_n)\cap\mathbb Z^n$ is finite and that its cardinality equals $E(n,k)$ for every $n\ge 3$ and $k\ge 0$. Taking $k=1$ gives the count in $Q_n$ itself.

## Source or original work

    Colin Olairez, Triangulation, Volume, and Symmetries of a Dihedral Group Analogue of the Permutohedron, arXiv:2610.28672v2 (30 October 2026). DOI 10.48550/arXiv.2610.28672. Section 6, Question 6.1, printed p. 21. The polytope is defined in Definition 3.1 using the action in Equation (2).

## Definitions and assumptions

    Let $n,k\in\mathbb{Z}_{\ge 0}$ with $n\ge 3$. Set $\rho=(1,2,\ldots,n)$ and let $D_{2n}$ act by the permutation matrices of Equation (2). Equivalently, index the coordinates by $\mathbb{Z}/n\mathbb{Z}$, with residue zero denoting paper label $n$. The two generators on these indices are $i\mapsto 3-i$ and $i\mapsto 2-i$. For a permutation $g$, the column-vector action is $(gx)_i=x_{g^{-1}(i)}$. Define
    $$
    Q_n=\operatorname{conv}_{\mathbb R}(D_{2n}\rho).
    $$
    Use the integer-coordinate lattice $\mathbb Z^n$ in the original coordinates and dilate about the origin. The case $k=0$ is included.
