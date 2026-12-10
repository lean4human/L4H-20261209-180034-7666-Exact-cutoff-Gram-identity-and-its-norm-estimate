# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact cutoff Gram identity and its norm estimate

## Original statement

    Let $G_m$ be the inner-face Apollonian networks ($G_0$ a plane $K_4$ with outer vertices $a,b,c$ and centre $o$; $G_{m+1}$ inserts a vertex in each inner triangular face joined to its three corners, keeping old edges, outer face never subdivided). For $0\le k<m$ let $H=V(G_k)$, $L=V(G_m)\setminus H$ and let $B_{m,k}$ be the $H\times L$ adjacency block of $G_m$. Let $f_k(v)$ be the number of inner faces of $G_k$ incident with $v$, and let $F_k$ be the symmetric zero-diagonal matrix with $F_k(u,v)$ equal to the number of inner faces of $G_k$ containing both $u\ne v$. Put $D_k=\operatorname{diag}(2^{-k}f_k(v):v\in H)$ and $Q_{m,k}=2^{-m}B_{m,k}B_{m,k}^T$. With $t=m-k$: $Q_{m,k}=(1-2^{-t})D_k+t\,2^{-m}F_k$ and $\|Q_{m,k}-D_k\|\le3(1+2t)2^{-t}$ (Euclidean operator norm).

## Source or original work

    Mathesis: radsarar-anando-2026-apollonian-second-eigenvalue, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23919070-mathoverflow-516405-revision-1-the-second-adjacency-eigenvalue-of/blob/1b4623251eba43fc8ea92a0e03b12da9bd235f6d/versions/v2/manuscript/apollonian-note/note.tex
    Statement location: quote_1: bytes 7213..7363 sha256 971b6c67b00d86c7700500e3d331512a3ec15af667989c4e6aad4d4f01b9f24d; quote_2: bytes 6735..7060 sha256 802a44076d64cc910fabcd342ef5385cfa7c14c68e9c6068e79498465348d3c7
    Mathesis target: mathesis-papers/10.5281-zenodo.23919070-mathoverflow-516405-revision-1-the-second-adjacency-eigenvalue-of/direct-a077f364a2144a8d91107ee3
    Source SHA-256: 196dad33910384199f138cb84d254d0d985750ce1a347d034778e510f2c08be2
    Target SHA-256: 72a0c1beacd89c72bde95e7a84479d7336210482592de73defb1dba6d42733f1
    Public package SHA-256: d5122567fd3a89684fa91befce6ba8b92a82329ad09724d2dc74ed977885d8ab

## Definitions and assumptions

    definitions: $G_m$ as in c1; $H=V(G_k)$, $L=V(G_m)\setminus H$, $B_{m,k}$ the $H\times L$ adjacency block of $G_m$. $f_k(v)$: number of inner faces of $G_k$ incident with $v$. $F_k$: symmetric, zero diagonal, $F_k(u,v)$ = number of inner faces of $G_k$ containing both $u\ne v$. $D_k=\operatorname{diag}(2^{-k}f_k(v))$, $Q_{m,k}=2^{-m}B_{m,k}B_{m,k}^T$. Norm = Euclidean operator norm.
    
    domains: $m,k$ natural numbers, $t=m-k$ positive integer.
    
    quantifiers: For all $m,k$ with $0\le k<m$.
    
    assumptions: $0\le k<m$ (the standing assumption of Section 2 where $Q_{m,k}$ is defined).
    
    boundaries: $t=1$ and $k=0$ included.
    
    nonvacuity: Any $k<m$; verify.py checks the exact integer identity for 26 cutoff–stage pairs.
    
    prerequisites: Face-count recurrences (each inner face splits into three; pair-face counts preserved), $f_k(v)\le3\cdot2^k$, row sums of $F_k$ equal to $2f_k(v)$, the row-sum bound for symmetric nonnegative matrices.
