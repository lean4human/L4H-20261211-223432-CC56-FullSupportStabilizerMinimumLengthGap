# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the minimum-length gap persist for full-support qubit stabilizer codes?

## Original statement

    For each integer $k\ge 4$, let $m_{\mathrm{iso}}(k)$ be the least positive length $n$ of a pair of full-support self-orthogonal additive codes of stabilizer dimension $k$ admitting a weight-preserving additive bijection that extends to no monomial transformation. Let $m_{\mathrm{pair}}(k)$ be the least positive length $n$ of a pair of such codes that admit a weight-preserving additive bijection and for which no monomial transformation carries one code onto the other.
    
    Does $m_{\mathrm{iso}}(k)<m_{\mathrm{pair}}(k)$ hold for every $k\ge 4$?

## Source or original work

    Ali Assem Mahmoud, Minimal Counterexamples of the MacWilliams Extension Theorem for Stabilizer Codes, 2026. Page twelve, Section Six dot Two, item four, the question of whether the gap persists.

## Definitions and assumptions

    The setting is qubits. Write $A=\mathbb F_2^2$. Each code $C\le A^n$ is an additive subgroup, equivalently a binary linear subspace. The stabilizer dimension is $\dim_{\mathbb F_2} C=k$, equivalently $|C|=2^k$. For $u_i=(a_i,b_i)$ and $v_i=(a_i',b_i')$, self-orthogonality means that $\sum_{i=1}^n(a_i b_i'-a_i' b_i)=0$ in $\mathbb F_2$ for all $u,v\in C$. Full support means that for every coordinate $i$ there exists $u\in C$ with $u_i\ne 0$. Both conditions apply to each code in the pair.
    
    The Hamming weight $\operatorname{wt}(u)$ is the number of nonzero coordinates of $u$. A weight-preserving additive bijection $f:C\to D$ satisfies $\operatorname{wt}(f(u))=\operatorname{wt}(u)$ for every $u\in C$. A monomial transformation has coordinates $M(u)_i=\tau_i(u_{\pi^{-1}(i)})$, where $\pi\in S_n$ and each $\tau_i$ belongs to $\operatorname{Sp}(2,2)$, the full additive automorphism group of $A$. It extends $f$ when $M(u)=f(u)$ for all $u\in C$. The codes are monomially equivalent when some such $M$ satisfies $M(C)=D$. Each minimum is taken over all positive lengths.
