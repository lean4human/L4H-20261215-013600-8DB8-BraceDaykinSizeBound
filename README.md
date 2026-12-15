# The Brace–Daykin size bound for covering union families

## Original statement

If no $r$ chosen members cover the ground set, with $r\ge 2$, and the family is covering, its size is at most $(r+2)2^n/2^{r+1}$.

## Source or original work

A. Brace and David E. Daykin supplied the cited finite set covering theorem.

## Definitions and assumptions

The ground set is the labeled finite set of the indicated size. A family consists of distinct subsets. Degrees count family members containing the point. Choices of members allow repetition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

The Minimum Degree of Four-wise Union Families

https://arxiv.org/pdf/2612.09658v1

File SHA-256: 8ea0b08f718add929d01346db26b05f2f97e18e9dbec32cada4c351dac46649c

Section 1, Theorem 1.1 and equation (1.3), page 1

Theorem 1.1 (Brace and Daykin [ BD ] ) . Suppose that $\mathcal{F}\subset 2^{X}$ is $r$ -wise union and covering. Then $|\mathcal{F}|\leq\frac{r+2}{2^{r+1}}\,2^{n}.$ (1.3)
