# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Direct and semidirect product decomposition of the generalized Clauser–Horne–Shimony–Holt (CHSH) groups

## Original statement

    Cui, Mehta, Mousavi and Nezhadi ask in §1.4, item 2, for a description of the groups $G_n$ in terms of direct and semidirect products of small familiar groups. Let $C_m$ denote a cyclic group of order $m$. Prove that for every natural number $n\ge2$ there is a group isomorphism 
    
    $$G_n\cong \bigl(C_{2n}\times C_2^{\,n-2}\bigr)\rtimes_{\alpha_n}C_n.$$
    
    Use the following action on $L_n=C_{2n}\times C_2^{\,n-2}$. Let $s$ be the standard generator of the $C_{2n}$ factor and $t_1,\ldots,t_{n-2}$ the coordinate generators of the $C_2$ factors. Set $t_{n-1}=s^n\prod_{i=1}^{n-2}t_i$ and $e_i=st_i$ for $1\le i\le n-1$, with $e_0=e_n=s$. The action $\alpha_n\colon C_n\to\operatorname{Aut}(L_n)$ sends the standard generator $c$ of $C_n$ to the automorphism given by 
    
    $$\alpha_n(c)(s)=e_1,\qquad \alpha_n(c)(t_i)=e_{i+1}e_1^{-1}\quad(1\le i\le n-2).$$
    
    For $n=2$, the product over the coordinate generators is empty and $t_1=s^2$.

## Source or original work

    David Cui, Arthur Mehta, Hamoon Mousavi and Seyed Sajjad Nezhadi. A generalization of CHSH and the algebraic structure of optimal strategies. Quantum 4, 346 (2020), DOI 10.22331/q-2020-10-21-346. The cited text is arXiv:1911.01593v5 (21 September 2021). §1.4, Further work, item 2, p. 7 (PDF p. 7). The presentation is at the opening of §5, p. 24. Theorem 5.7, p. 26, identifies the presented group with the matrix group of Alice’s observables.

## Definitions and assumptions

    Fix a natural number $n\ge2$. The group $G_n$ is the group presented in §5 of the paper, with generators $P_0,P_1,J$ and the following relators, each set equal to $1$.
    
    $$P_0^n,\quad P_1^n,\quad J^n,\quad [J,P_0],\quad [J,P_1],\quad J^i(P_0^iP_1^{-i})^2\quad (1\le i\le\lfloor n/2\rfloor).$$
    
    An empty direct product denotes the trivial group.
