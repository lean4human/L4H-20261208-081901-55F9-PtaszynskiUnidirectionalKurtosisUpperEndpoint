# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ptaszyński’s sharp upper endpoint for winding-current kurtosis in a unidirectional cycle

## Original statement

    Fix a finite cycle size $N\ge 2$. Let $k=(k_1,\ldots,k_N)$ be the strictly positive clockwise rates of the cycle. Define the inverse-rate power sums and the winding-current kurtosis by
    
    $$
    R_j(k)=\sum_{i=1}^{N}k_i^{-j},\qquad
    K(k)=\frac{15R_2(k)^2}{R_1(k)^4}-\frac{20R_3(k)}{R_1(k)^3}
         +\frac{6R_4(k)}{R_1(k)^2R_2(k)}.
    $$
    
    Prove that $K(k)<1$ for every such vector, and that the supremum of $K(k)$ over all such vectors is $1$ for each fixed $N$. Thus no finite positive rate vector in this domain attains the endpoint.

## Source or original work

    Krzysztof Ptaszyński, Bounds on skewness and kurtosis of steady state currents, Phys. Rev. E 106, 024119 (2022), DOI 10.1103/PhysRevE.106.024119, arXiv:2204.08421v4. arXiv:2204.08421v4, § III E 1, p. 8, Eq. (77), upper branch, and Appendix, pp. 15–16. Equation (77) gives the upper endpoint 1 in the one-exceptional-rate family, with $A\to0$ after the scaling $a=A/N$. The text below Eq. (81) and the Appendix identify the slow-transition limit $a\to0$. The Appendix describes the reduction of the extrema over arbitrary rates to this family as a numerical conjecture.

## Definitions and assumptions

    $N$ ranges over the natural numbers at least two. Each clockwise successor rate $k_i$ is a finite strictly positive real, with repetitions allowed. For $N=2$ the two successive stages are $1\to2$ and $2\to1$, with the $1\to2$ step marked for the winding count. $K$ is the fourth scaled winding-current cumulant divided by the second, as in Eq. (4). The reciprocal-rate expression uses the Appendix renewal formulas (A.2), (A.4) and (A.7)–(A.10).
