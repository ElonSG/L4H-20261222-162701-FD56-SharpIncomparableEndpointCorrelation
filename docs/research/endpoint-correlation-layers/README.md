# Endpoint correlation for two classes of posets

Benoît Vignali asks whether the normalized first-last correlation is at least
25/27 for incomparable endpoints in every finite poset. Here $x$ is minimal,
$y$ is maximal, and $x\parallel y$. Let $Q=P-\{x,y\}$, let $D$ be the members of
$Q$ below $y$, and let $U$ be the members above $x$. Write $e(S)$ for the number
of linear extensions and
$$
r=\frac{|P|-1}{|P|}\frac{e(P)e(Q)}{e(P-x)e(P-y)}.
$$
[Conjecture 4, Section 6, page 5](https://hexagonmath.org/pdf/2612.02502v1#page=5)

## A mixed middle layer

Suppose $Q=L\oplus(D_0+U_0+Z)\oplus H$, where $+$ denotes disjoint union
and $\oplus$ denotes ordinal sum. Assume $D=L\cup D_0$ and $U=U_0\cup H$.
The five component posets may have arbitrary internal orders. Let
$m,q,a,b,z$ count the elements of $L,H,D_0,U_0,Z$, with $a,b\ge1$.
Put $s=a+b+z$ and $n=m+q+s+2$. Then
$$
r=\frac{n-1}{n}\left(1+\frac{s+1}
{(m(b+1)+s+1)(q(a+1)+s+1)}\right)\ge\frac{13}{14}.
$$
Equality holds exactly when $m=q=2$, $a=b=1$, and $z=0$.

First count the four extensions with the outer layers omitted. Adjoining
$x$ makes it the least member of the $U_0$ component. Adjoining $y$ makes
it the greatest member of the $D_0$ component. These operations preserve
the internal extension counts of the two components. The multinomial
interleaving counts give ratios to $e(D_0+U_0+Z)$ of
$$
A_0=(s+1)/(b+1),\qquad B_0=(s+1)/(a+1),\qquad
J_0=(s+1)(s+2)/((a+1)(b+1))
$$
for inserting just $x$, just $y$, and both, respectively.

Each fixed extension of the outer layers gives $m$ extra early gaps for
$x$, before a member of $L$, and $q$ extra late gaps for $y$, after a member
of $H$. If both endpoints are placed within the middle region, the count
is unchanged. Otherwise the extra choices give $mB_0+qA_0+mq$ additional
possibilities per middle extension. The resulting single-insertion ratios
are $A=m+A_0$ and $B=q+B_0$. The joint ratio is $AB+J_0-A_0B_0$.
Substitution gives the formula for $r$.

For $n\ge14$, $(n-1)/n\ge13/14$ and the correction is strictly positive.
For $4\le n\le13$, the five nonnegative parameters $m,q,a-1,b-1,z$ have
total at most nine. Enumerating their 2,002 possible tuples by integer
cross-multiplication yields the stated equality case. The Lean arithmetic
proof checks this finite range by kernel reduction and the infinite range
symbolically.

## An ordinal cut that separates the two endpoint neighborhoods

Suppose $Q=Q_1\oplus Q_2$, $D\subseteq Q_1$, and $U\subseteq Q_2$.
Both factors may include neutral elements with arbitrary relations within
their factor. Then $r\ge25/27$.

Fix a uniformly random extension of $Q$. Let $A$ be the number of allowed
gaps for $x$ and $B$ the number for $y$ before either is inserted. An
empty neighborhood permits all gaps. The uniform extensions of
$Q_1,Q_2$ are independent. $A$ depends only on the second factor and $B$
only on the first, so $\mathbb E[AB]=\mathbb EA\,\mathbb EB$.
The last position from $D$ precedes the first from $U$, with the same
conclusion if either neighborhood is empty. Consequently there are
$A+B-n+1\ge1$ common gaps, where $n=|P|$. In distinct gaps there is one
insertion order. In a common gap there are two. Thus
$$
r=\frac{n-1}{n}\left(1+
\frac{\mathbb EA+\mathbb EB-n+1}{(\mathbb EA)(\mathbb EB)}\right).
$$
Write $S=\mathbb EA+\mathbb EB$. Then $n\le S\le2n-2$. The product in the
denominator is at most $S^2/4$. The identity
$$
n^2(S-n+1)-S^2=(S-n)(n^2-n-S)
$$
has a nonnegative right-hand side since $n^2-n-S\ge(n-1)(n-2)\ge0$.
The correction is at least $4/n^2$. Vignali's identity now gives
$$
\frac{n-1}{n}(1+4/n^2)-25/27=\frac{(n-6)^2(2n-3)}{27n^3}\ge0.
$$
The class contains the equality example of two blocks of size two from
the original paper. Taking both factors to be two-element antichains,
with one active and one neutral element per factor, gives extension counts
$(e(P),e(Q),e(P-x),e(P-y))=(57,4,14,14)$ and $r=95/98$.

## Reproduction and scope

The counting bridges are written arguments. The Lean arithmetic checks use
Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679.
The declaration EndpointLayers.sharp checks the first inequality and
equality conditions for the closed formula. EndpointLayers.separatedBound
checks the second inequality after substitution of the gap counts. Both
passed trust-zero compilation and independent leanchecker replay.
EndpointWitness.lean checks that the eight-element equality example has
the endpoints and incomparability required by the admitted definitions.

The program endpoint_counts.rs independently counts extensions by repeatedly
selecting a minimal element in each of the four induced posets. It checks
the 13/14 equality example, a larger mixed-middle example with both active
groups of size two and a neutral point, and the example with a neutral point
in each ordinal factor. Compile with:

    rustc --edition 2021 -D warnings -O endpoint_counts.rs -o endpoint_counts
    ./endpoint_counts

The first result allows missing cross-relations between all of $D_0$ and
$U_0$. The second allows neutral points inside both factors. The
unrestricted poset conjecture remains open.
[Previous neutral-layer result](https://github.com/lean4human/L4H-20261222-162701-FD56-SharpIncomparableEndpointCorrelation/issues/2#issuecomment-8225846255)
[Other special cases](https://github.com/lean4human/L4H-20261222-162701-FD56-SharpIncomparableEndpointCorrelation/issues/3)

The previous neutral-layer calculation places all neutral elements in one
ordinal interval. Here the mixed layer uses incomparable endpoint neighborhoods,
and the separated case allows neutral elements inside either ordinal factor.

The exact independent Rust counts in the order used above were

| Case | Four extension counts | Ratio |
| --- | --- | --- |
| Equality example | 104, 8, 28, 28 | 13/14 |
| Two active groups of size two and one neutral element | 3040, 240, 960, 720 | 19/20 |
| Ordinal cut with neutral elements in both factors | 57, 4, 14, 14 | 95/98 |

For Lean replay, run the modules in a Lean 4.35.0 Lake workspace with the
stated Mathlib revision. Build the topic's [unchanged frozen Target.lean](https://github.com/lean4human/L4H-20261222-162701-FD56-SharpIncomparableEndpointCorrelation/blob/043b643d378c18644a899ddaada517e97006edaf/lean/targets/proposition/Target.lean)
as module Target before compiling EndpointWitness.lean. Lean's arithmetic
certificate ranges over a finite superset of the 2,002 tuples needed for
the small-order inequality.

Codex (GPT-6) derived the counting formulas, proved the arithmetic claims in
Lean, implemented the independent replay and checked the frozen definitions.
A second Codex (GPT-6) session audited the scope and replayed the checks.
The original note and auxiliary code are contributed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
