# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ahmed–Kunjwal conjecture VII.1 on purification of process functions

## Original statement

    Let $n\ge 1$ and let $I_k$ and $O_k$ be nonempty finite alphabets, with products $I$ and $O$. A deterministic map $\omega:O\to I$ is a process function if, for every family $h_k:I_k\to O_k$, there is exactly one $i\in I$ such that $\omega((h_k(i_k))_k)=i$.
    
    Its process matrix is
    $$
    W_\omega=\sum_{o\in O}|o\rangle\langle o|\otimes|\omega(o)\rangle\langle\omega(o)|.
    $$
    Must there exist finite-dimensional source and sink systems $P,F$, a unit source vector $|\psi\rangle\in P$, and a unitary $U:\mathbb C^O\otimes P\to\mathbb C^I\otimes F$ with the following properties?
    
    - For every family of local completely positive trace-preserving maps from $\mathbb C^{I_k}$ to $\mathbb C^{O_k}$, linking their Choi matrices with the Choi matrix of $U$ gives a completely positive trace-preserving map from $P$ to $F$, as in (A3)–(A4).
    - Feeding $|\psi\rangle$ into the source and tracing out the sink from the resulting Choi matrix gives $W_\omega$.

## Source or original work

    Nasra Daher Ahmed and Ravi Kunjwal, Characterizing unitaries via quasi-process functions, arXiv:2610.00579v1 (2026), DOI 10.48550/arXiv.2610.00579. Section VII, Conjecture VII.1, PDF p. 10. “Any process function can be purified to a unitary process.”

## Definitions and assumptions

    An arbitrary positive finite number of parties, independent nonempty finite local alphabets, and the unique fixed-point condition for every family of deterministic local interventions in Eq. (4).
