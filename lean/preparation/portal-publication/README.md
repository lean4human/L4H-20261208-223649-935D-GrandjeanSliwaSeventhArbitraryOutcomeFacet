# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Grandjean et al.’s facet conjecture for the arbitrary-outcome generalization of Śliwa’s seventh Bell inequality

## Original statement

    For every integer $K\ge 2$, does the supporting inequality (B1) $I_K(p)\ge 6(K-1)$ define a facet of the local polytope $L_K$? In other words, does its equality face $F_K$ have affine codimension one in $L_K$?
    
    $$
    F_K=\{p\in L_K:I_K(p)=6(K-1)\},\qquad
    \dim_{\mathrm{aff}}F_K+1=\dim_{\mathrm{aff}}L_K.
    $$

## Source or original work

    Basile Grandjean, Yeong-Cherng Liang, Jean-Daniel Bancal, Nicolas Brunner, and Nicolas Gisin, Bell inequalities for three systems and arbitrarily many measurement outcomes, arXiv:1204.3829v2 (17 May 2012), Appendix B, PDF pp. 5–6. Phys. Rev. A 85, 052113 (2012), DOI 10.1103/PhysRevA.85.052113.

## Definitions and assumptions

    Alice, Bob and Charlie each have two measurement settings, numbered $1,2$. Each setting has outcomes $0,\ldots,K-1$. Let $p(a,b,c\mid x,y,z)$ be the joint outcome probability table. The local polytope $L_K$ is the convex hull of the deterministic tables, each obtained by assigning an outcome in advance to both settings for each party. Its affine dimension is taken in the full joint probability coordinates.
    
    For an outcome expression $X$ at its indicated settings, let $[X]_K$ be its least nonnegative residue and let $E_K(X)=\langle[X]_K\rangle_p=\sum_{j=0}^{K-1}j\,\Pr_p(X\equiv j\pmod K)$. Set $S=A_1+B_1+C_1$ and $T=A_2+B_2+C_2$. The sum in (B1) runs over the three cyclic permutations of $A,B,C$, including the identity, and accounts for all six mixed-setting terms.
    
    $$
    \begin{aligned}
    I_K(p)={}&2E_K(S)+2E_K(-S-1)+E_K(-S)\\
     &+3E_K(-T-1)+E_K(T-1)+E_K(T)\\
     &+\sum_{\mathrm{cyc}}\bigl(E_K(-A_2+B_1+C_1)+E_K(-A_1+B_2+C_2)\bigr).
    \end{aligned}
    $$
