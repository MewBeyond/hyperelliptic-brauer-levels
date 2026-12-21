# Brauer levels of torsors in hyperelliptic twist families

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean companion](../lean/README.md) · [Third-party notices](../THIRD_PARTY_NOTICES.md)

This AI-collaborative preprint has not been peer reviewed. The results are conditional on the arithmetic inputs described below.

## Common hypotheses

Fix a number field $`K`$, an integer $`g\ge 2`$ and a separable $`f\in K[x]`$ of degree $`2g+1`$ with splitting field $`M`$ and $`\mathrm{Gal}(M/K)=S_{2g+1}`$. Put $`J=\mathrm{Jac}(y^2=f(x))`$. Fix a finite set $`S`$ containing the infinite places, those above two, the bad places of $`J`$ and those ramified in $`M/K`$, with $`(M/K,S,2)`$ unpacked in Smith's sense. Fix globally realizable local quadratic characters on $`S`$. For sufficiently large $`H`$, count each matching quadratic character $`\chi`$ once with equal weight if $`\prod_{v\notin S,\ \chi\ \mathrm{ramified}} Nv\le H`$, allowing the trivial character. For $`A=J^\chi`$ let $`\epsilon`$ be the fixed parity of the two-Selmer dimension. Assume P2 for these twists. Count $`A`$-torsors up to $`A`$-equivariant isomorphism in $`H^1(K,A)`$. The joint error is in total variation and gives no unbounded moment estimate by itself. For fixed $`h\ge1`$ the relative depth asymptotics use $`b\to\infty`$ and $`b=o(\sqrt{\log\log\log H})`$. For growing width we require $`h\to\infty`$ and $`(\epsilon+2h)^2(b+1)=o(\sqrt{\log\log\log H})`$ with $`b\ge0`$.

The set of places is chosen before the local tuple. For every finite module killed by two for the splitting group and every prime outside $`S`$, the tame ramification map from classes unramified outside that prime and $`S`$ must be onto the decomposition invariants of the negative Tate twist. Each twist contributes one observation, even when the numbers of torsors differ.

## What the test sees

Write $`G=\mathrm{Sha}(A/K)[2^\infty]`$. For $`x\in G`$ let $`X_x`$ be its torsor, and put $`d_b(x)=\mathrm{ord}(x\bmod 2^bG)`$. For every $`b\ge0`$ the full subgroup killed by $`2^b`$ satisfies

```math
X_x(\mathbb A_K)^{\mathrm{Br}(X_x)[2^b]}\ne\varnothing
\quad\Longleftrightarrow\quad x\in 2^bG.
```

The evaluation sums of the classes in this subgroup coming from local constants at every place form exactly $`\frac{1}{d_b(x)}\mathbb Z/\mathbb Z`$. The proof treats the possible nonzero multiple in the Picard lift. A separate subgroup theorem accounts for classes outside the locally constant part.

For $`a\ge 1`$ let $`N_{a,b}`$ count the surviving classes of exact period $`2^a`$. The joint law includes every entry, the rank, all surviving widths, the logarithm of the group order and the multiset of trajectories for the nonzero classes. Start the nullity chain $`R`$ with the limiting nullity of uniform alternating binary matrices of size $`2d+\epsilon`$ as $`d\to\infty`$. Use a fresh matrix of size $`R_j`$ for the next state. The model table is

```math
N_{a,b}^{\mathrm{model}}=
2^{\sum_{j=b+1}^{b+a}(R_j-\epsilon)}
-2^{\sum_{j=b+1}^{b+a-1}(R_j-\epsilon)}.
```

## A rare conditional law

Fix $`h\ge1`$ and let $`E_{h,b}`$ mean survival of $`2h`$ independent order-two classes. Set $`s=\epsilon+2h`$, $`q_j=2^{-j(j-1)/2}`$ and $`\eta_H=\exp(-c\sqrt{\log\log\log H})`$ for a suitable constant $`c>0`$. The joint error is $`O(\eta_H)`$. Uniformly for $`b\ge0`$,

```math
\Pr_H(E_{h,b})=
C_s q_s^b+O_s(q_{s+2}^b+\eta_H),
\qquad
C_s=q_s\prod_{i=1}^s\frac{1-2^{1-2i}}{1-2^{-i}}.
```

Whenever the event has positive probability, the conditional law of $`\log_2\#G-2h(b+1)`$ differs from its limit by

```math
O_s\!\left((q_{s+2}/q_s)^b+\eta_H/q_s^b\right)
```

in total variation. A sufficiently small upper bound on $`\eta_H/q_s^b`$ ensures positive probability. The limit is twice a sum of independent geometric variables on the nonnegative integers. Their successive mass ratios are $`2^{-2s-1}4^{-i}`$ for $`i\ge0`$ and $`2^{-2\epsilon-1}4^{-i}`$ for $`0\le i<h`$. The paper also gives a first-hitting construction, matching lower bounds in the model and an exact formula below the moving cutoff.

## Two refinements and a waiting time

Put $`q=q_s`$, $`r=q_{s+2}`$, $`u=q_{s+4}`$, and let $`P(n,j)`$ be the probability of nullity $`j`$ for the binary alternating matrix of size $`n`$. Theorem 4 gives a second term with its sign.

```math
\Pr_H(E_{h,b})=C_s q^b-\Lambda_s r^b+O_s(u^b+\eta_H),
\qquad
\Lambda_s=\frac{P(s+2,s)+r-q}{q-r}\,C_{s+2}>0.
```

In the fixed-width growing-depth window the conditional total variation distance is asymptotic to $`(\Lambda_s/C_s)(r/q)^b`$ for the excess and for the full profile of the group with its rank. Given survival, let $`T`$ count how many further consecutive levels have $`2h`$ independent survivors. Its limiting probability at $`k\ge0`$ is $`(1-q)q^k`$. Corollary 2 gives the exact model distance from this law for every $`b`$. Only the atom at zero can have a deficit.

For growing width put $`L=b+1`$, $`\rho=\mathrm{rk}\,A(K)`$ and $`t_\epsilon=2^{-2\epsilon-1}`$. In the window of the common hypotheses the two triples

```math
\big(\rho,\log_2\#G-2hL,2^LG\big)\ \text{given } E_{h,b},
\qquad
\big(\rho,\log_2\#G,G\big)\ \text{without conditioning}
```

have total variation distance asymptotic to

```math
\frac{4}{3}\,t_\epsilon\,4^{-h}
 \prod_{i\ge0}(1-t_\epsilon\,4^{-i}).
```

Both laws sample twists at the same height. Groups are taken up to isomorphism. Theorem 5 gives the same leading term for the second and the third coordinate separately.

## Arithmetic inputs and reproduction

P2 refers to [Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L176-L179) and [Proposition 30.3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L50649-L50715). Section 4 also derives the required realization from finiteness, duality and reciprocity. Section 5 checks the precise scope of [Smith I](https://arxiv.org/abs/2207.05674v2) and [Smith II](https://arxiv.org/abs/2207.05143v2). Section 7 derives the finite transition from the random matrix definition and explains the printed product discrepancy. The formal companion lists the imported arithmetic facts separately.

To rebuild the A4 PDF with the same cached Tectonic bundle and fonts, put the source in an empty directory and run the following there using Tectonic 0.17.0.

```powershell
[System.Environment]::SetEnvironmentVariable('SOURCE_DATE_EPOCH','1797724800')
tectonic -C --keep-logs --color never main.tex
```
