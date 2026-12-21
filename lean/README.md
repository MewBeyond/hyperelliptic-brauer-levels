# Verifying the Brauer level laws

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

[Paper](../paper/main.pdf) · [Statement guide](Conventions.lean) · [Verification transcript](verify.log) · [Third-party notices](../THIRD_PARTY_NOTICES.md)

This is the Lean 4.24.0 companion to an AI-collaborative preprint that has not been peer reviewed. The arithmetic applications are conditional. The finite group, random matrix and discrete probability arguments are proved here.

## Common hypotheses

Fix a number field $`K`$, an integer $`g\ge 2`$ and a separable $`f\in K[x]`$ of degree $`2g+1`$ with splitting field $`M`$ and $`\mathrm{Gal}(M/K)=S_{2g+1}`$. Put $`J=\mathrm{Jac}(y^2=f(x))`$. Fix a finite set $`S`$ containing the infinite places, those above two, the bad places of $`J`$ and those ramified in $`M/K`$, with $`(M/K,S,2)`$ unpacked in Smith's sense. Fix globally realizable local quadratic characters on $`S`$. For sufficiently large $`H`$, count each matching quadratic character $`\chi`$ once with equal weight if $`\prod_{v\notin S,\ \chi\ \mathrm{ramified}} Nv\le H`$, allowing the trivial character. For $`A=J^\chi`$ let $`\epsilon`$ be the fixed parity of the two-Selmer dimension. Assume P2 for these twists. Count $`A`$-torsors up to $`A`$-equivariant isomorphism in $`H^1(K,A)`$. The joint error is in total variation and gives no unbounded moment estimate by itself. For fixed $`h\ge1`$ the relative depth asymptotics use $`b\to\infty`$ and $`b=o(\sqrt{\log\log\log H})`$. For growing width we require $`h\to\infty`$ and $`(\epsilon+2h)^2(b+1)=o(\sqrt{\log\log\log H})`$ with $`b\ge0`$.

## Reading the interface

Start with [Conventions.lean](Conventions.lean) in the namespace `Levels.Article`. The file gives a mathematical interpretation of the abstract data and states the implications that connect them. The construction of the Jacobian, the cohomology groups and Smith's arithmetic comparison are external.

- [Family](Levels/Family.lean) represents quadratic characters by continuous additive signs. A global seed realizes the chosen local tuple. Eligibility requires equality on the decomposition groups at the chosen places, together with the norm bound on the exact ramification support outside them. The finite sample indexes characters. Each observation contains the whole torsor table.
- [Site](Levels/Brauer.lean) supplies the restriction, Picard maps, local data, adelic evaluation sums, pairing and subgroup of locally constant classes for a marked torsor. The target of evaluation is the additive rational circle. The bracket is the kernel of multiplication on the entire Brauer group. `Site.Creutz` is the subgroup reduction inside the Albanese subgroup.
- [Geometric Kummer data](Levels/Geometric.lean) give a surjective permutation action, divisible points, finite geometric two-torsion and the presentation by alternating forms modulo the Weil line. The representative map on bilinear forms need only have the listed properties on alternating forms. One may extend from this subspace using a vector space complement.
- [Foundations](Levels/Realization.lean) uses finiteness from [P2, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L176-L179), the geometry above, local solubility, Picard and Hochschild–Serre exactness, the rational theta input, alternating nondegenerate duality, Manin comparison, subgroup reduction and the [constant maps](Levels/Reciprocity.lean) with Brauer–Hasse–Noether exactness. The direct sum of the local Brauer groups is represented by a single additive group. A section of the invariant sum is required at one finite place. The [prescribed value of P2, Proposition 30.3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L50649-L50715) is derived for the two-primary setting. A second entry point, `Site.Inputs`, accepts this value directly.
- [Kummer](Levels/Kummer.lean) uses a surjective quotient of the infinite Selmer group with divisible kernel and the specified size of its first layer. The entire rank sequence is computed from its finite kernels. The [Smith input](Levels/Smith.lean) is the [absolute error sum](Levels/Pointwise.lean) on nonincreasing rank sequences in the finite, populated sample of fixed parity. The transition is defined by counting alternating forms. See Sections 5 and 7 of the paper for the family identification and the product discrepancy in [Smith II](https://arxiv.org/abs/2207.05143v2).

## Where to check the deductions

The following names are relative to `Levels`. `Article.Inputs` has three fields, for the genus, the preceding geometric and arithmetic data at each character, and the Smith estimate. The pointwise detection statements need only one twist.

| Claim | Main declarations | Source |
| --- | --- | --- |
| Rank obstruction and geometric vanishing | `Geometry.Exact.vanishing` | [Invariant](Levels/Invariant.lean), [Transport](Levels/Transport.lean), [Geometric](Levels/Geometric.lean) |
| Pairing and lifting | `eval_annihilator`, `decompose`, `Hyperbolic.prescribe`, `Site.Foundations.realizes` | [Alternation](Levels/Alternation.lean), [Hyperbolic](Levels/Hyperbolic.lean), [DualValues](Levels/DualValues.lean), [Realization](Levels/Realization.lean) |
| Full bracket and exact image | `Article.detection`, `Article.trajectory_image`, `Site.first_failure` | [Detection](Levels/Detection.lean), [FirstFailure](Levels/FirstFailure.lean) |
| Symmetric group and rank inputs | `Roots.universal_zero`, `Roots.fixed_sign`, `Kummer.Exact.rank` | [Universal](Levels/Universal.lean), [CycleCount](Levels/CycleCount.lean), [RankStep](Levels/RankStep.lean) |
| Groups, counts and multiplicities | `Primary.reconstruct`, `Article.period_table`, `Twist.Good.observe_eq` | [Reconstruct](Levels/Reconstruct.lean), [TraceCount](Levels/TraceCount.lean), [Observations](Levels/Observations.lean) |
| Matrix probabilities | `Mat.law`, `Mat.grass_product`, `Mat.radical_bound`, `Mat.entry_limit` | [Uniform](Levels/Uniform.lean), [Grassmann](Levels/Grassmann.lean), [RadicalBound](Levels/RadicalBound.lean), [Entrance](Levels/Entrance.lean) |
| One transfer of the full sequence | `Path.chain_limit`, `Batch.Pointwise.events`, `Article.joint` | [RawChain](Levels/RawChain.lean), [Pointwise](Levels/Pointwise.lean), [Smith](Levels/Smith.lean) |
| Weighted first hit and the omitted tail | `Path.first_hit`, `Path.tilted_prefix`, `Path.missed_bound` | [Tilt](Levels/Tilt.lean), [TiltLaw](Levels/TiltLaw.lean), [TiltBound](Levels/TiltBound.lean) |
| Conditional order and geometric variables | `Article.orders`, `Path.low`, `Digits.geometric_sum` | [Conditional](Levels/Conditional.lean), [DigitsInd](Levels/DigitsInd.lean), [GeometricLaw](Levels/GeometricLaw.lean) |
| Second term and joint profile | `Article.rare`, `Article.sharp`, `Family.uniform_report` | [TwoTerms](Levels/TwoTerms.lean), [SharpTV](Levels/SharpTV.lean), [ProfileResults](Levels/ProfileResults.lean) |
| Growing width and the residual group | `Article.residual_group`, `Path.renewal_exact`, `Article.wide` | [ResidualGroup](Levels/ResidualGroup.lean), [Renewal](Levels/Renewal.lean), [WideResults](Levels/WideResults.lean) |
| Remaining successful levels | `Batch.delay_event`, `Path.run_exact`, `Article.remaining` | [Delay](Levels/Delay.lean), [RunTV](Levels/RunTV.lean), [DelayRate](Levels/DelayRate.lean) |
| Period shift and prescribed examples | `period_shift`, `Family.prescribed`, `Family.shape_limit` | [PeriodShift](Levels/PeriodShift.lean), [Shapes](Levels/Shapes.lean) |

Index $`i`$ of a trace stands for column $`R_{i+1}`$. Entry `counts i b` has exact period $`2^{i+1}`$. The trajectory multiset records the multiplicity of every infinite order sequence. The word model omits trailing zeroes and uses the letter $`j`$ for the positive part $`j+1`$. All probabilities of events are sums of nonnegative discrete weights. Total variation is the supremum of absolute differences on predicates.

For $`s=\epsilon+2h`$ and $`q_j=2^{-j(j-1)/2}`$, the survival event is $`w_b\ge 2h`$. The corresponding model event and the actual excess are

```math
R_{b+1}\ge s,\qquad
Z_b=\log_2\#G-2h(b+1),\qquad
G=\mathrm{Sha}(A/K)[2^\infty].
```

The actual rank is subtracted from each observed Selmer column. Replacing that rank by the parity on every observed twist would change the statistic. In the growing-width comparison, `Record.bits` is the excess, `Record.shape` is the full width sequence of $`2^{b+1}G`$, and `Record.rank` retains the rank. The reference is the unconditioned triple for the same height sample.

Given survival, `delay` counts additional consecutive levels at which the same width threshold is met. The geometric comparison uses mass $`(1-q_s)q_s^k`$ for $`k\ge0`$. In the model only the atom at zero can have a deficit. The exact distance and its transfer to the family are proved for the full distribution.

## Independent verification

Use Lean 4.24.0 with prebuilt Mathlib v4.24.0 and its dependencies on `LEAN_PATH`. Keep previously compiled project modules off that path. The compiler and library search path may also be supplied as `-Lean` and `-MathlibPath`. In PowerShell 7 or Windows PowerShell 5.1 run the following from this directory.

```powershell
.\verify.ps1 -HashesOnly
.\verify.ps1 -Jobs 4
```

The first command checks the relative SHA-256 inventory. The second also builds 163 modules including `Conventions` with `--trust=0 -DwarningAsError=true`. Each run starts from a new empty directory under the sibling `work` directory. The driver validates its location before removing it. Use `-Jobs 1` for a serial build. Parallel completion order has no effect on the fixed order in the transcript.

[Check.lean](Check.lean) prints 287 definitions and types and checks the signatures and individual foundations of 847 named theorems. The driver independently scans the source names. [Kernel.lean](Kernel.lean) imports only libraries into a fresh environment at trust level zero, replays all 2,240 distinct project declarations and checks every proof name. The 1,650 theorem entries include five exact repeats. Each repeated name must have identical universe parameters, type and proof. The combined foundations are `propext`, `Classical.choice` and `Quot.sound`.

The default mode compares the complete transcript and inventory byte for byte. For intentional source revisions only, `-Refresh` generates new copies after successful verification. The notices above give the provenance of the verification tools.
