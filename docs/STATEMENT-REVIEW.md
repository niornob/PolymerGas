# How the formal statements correspond to the draft

These are AI-assisted comparison notes. A separate expert review of the translation is still recommended. Read the [companion draft](../paper/draft.pdf) alongside these notes. The TeX line references identify locations in the [fingerprinted source files](sources.sha256). Only the PDF is bundled.

## Block order in 4.3(ii)

The revised prescription (`low-activity-section.tex`, line 267) and appendix (`low-activity-clusters.tex`, line 229) follow [TimeBlocks.balanced](../PolymerGas/Cubical/Balanced.lean#L10). Starting at slice zero, each of the first `M % m` blocks receives one extra slice. Both [Suppression](../PolymerGas/Pressure/MainExtended.lean#L37) and [cluster_bounds](../PolymerGas/Activity/ClusterBounds.lean#L18) use that construction.

For example, with six slices and four blocks, both use lengths **2, 2, 1, 1**. The original wording also allowed **2, 1, 2, 1**. Block membership affects which labels form a polymer and the size used in the weighted sums.

## How the comparison was made

The project review enumerated the theorem, proposition and corollary environments in the eight [fingerprinted TeX files](sources.sha256) and compared them with the [register](../PLAN.md#target-register). This gives 16 primary statements, Corollary B.2 and cited Theorem 6.1. Definition 4.2 supplies hypotheses. The review inspected the types from a fresh `import PolymerGas` using `#check` and `#print axioms` for all 18 and the separate `Thermal.thermal_defects`. It also printed the main bundled predicates and checked the auxiliary declarations that connect them to the observables. The two temporary review files ran with `lake env lean -DwarningAsError=true`. Every one of the 19 direct axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`.

The mathematical comparison below is a human-readable assessment of the translation. Lean checks implications between formal propositions. The [build and replay](VERIFICATION.md) cannot by themselves establish that the English and the formal types express the same assertion.

<details>
<summary>Reproduce the two extra checks for B.1 and 4.3(ii)</summary>

```lean
import PolymerGas
open PolymerGas Matrix
open scoped Classical
noncomputable section
-- Read both transposes in B.1 literally in the oriented bases.
example {R : Type} [CommRing R] {X : Cellular R} (Y : Dual X) (p : ℤ) :
    (∀ x, X.d p (Y.vartheta p x) = Y.vartheta (p+1) (Y.boundary p x)) ∧
    (∀ x, Y.vartheta p (Y.d p x) = (((X.bd p)ᵀ)ᵀ).mulVecLin (Y.vartheta (p+1) x)) ∧
    (∀ x, X.d p (Y.vartheta p x) = Y.vartheta (p+1) ((((Y.bd p)ᵀ)ᵀ).mulVecLin x)) := by
  simpa only [Matrix.transpose_transpose] using Y.intertwine p

example : (Cubical.TimeBlocks.balanced 6 4 (by decide)).cut 2 = 4 := by rfl
end
```

</details>

The standing assumptions (`draft-sections.tex`, line 183) are $N\ge2$, $1\le P\le d-1$, oriented finite cells, cell closures that are unions of cells and the stated dual incidence rule. The finite proofs use their signed matrices and product bases. A `Cellular` supplies boundary squared zero. A `Dual` supplies complementary cell bijections and transposed incidences. These are the algebraic data of the manuscript. The translation from a topological cellulation to these data is an interpretation at the boundary of the formalization. The periodic cubical applications have concrete constructions. In most trace declarations the physical degree is $P=p+1$. In formulas acting directly on a differential, its source degree can instead be $P$ itself. A `NeZero N` binder includes every manuscript modulus, and `NeZero M` means $M\ge1$.

## Quantum and spacetime identities

| Draft | Lean | Comparison |
|---|---|---|
| 2.1 (`draft-sections.tex`, line 358) | [Quantum.spatialWT](../PolymerGas/Quantum/Logicals.lean#L85) | Both inputs are cycles. Both preserve the joint fixed space. For each boundary the theorem gives the stabilizer product, the identity action on the code and equality of restrictions for homologous cycles. The full matrix commutator has exponent $-(-1)^P I$. The [code and operators](../PolymerGas/Quantum/Code.lean#L15) use the same signed star and shift. |
| 2.2 (`draft-sections.tex`, line 475) | [Trace.neutral](../PolymerGas/Trace/Neutral.lean#L49) | The trace of the $M$th power uses the $z$ then $x$ factors at $\beta/M$. The sum is over all cochains. The [four weights](../PolymerGas/Quantum/Weights.lean#L11) include the vertical $1/N$, the constant source modes and the $(-1)^P$ Fourier sign. The [time difference](../PolymerGas/Geometry/Spacetime.lean#L23) cancels at $M=1$. There is no Hermiticity restriction. |
| 2.3 (`draft-sections.tex`, line 787) | [Trace.spatial](../PolymerGas/Trace/Spatial.lean#L48) | The first step is $Z W_\nu F T_\mu$ with $Z,F$ the two exponential factors. The remaining power is $M-1$. The electric phase uses the initial slice and the positive magnetic shift uses slab zero. No limit or quotient by the neutral trace has replaced the identity. |
| 2.4 (`draft-sections.tex`, line 1225) | [Trace.background](../PolymerGas/Trace/Background.lean#L53) | The first step is $W_\nu U_m Z T_\mu U_e F$, then $M-1$ steps of $U_m Z U_e F$. The [twists](../PolymerGas/Quantum/Twists.lean#L33) use the shifted-to-original eigenvalue ratio. The [lifts](../PolymerGas/Geometry/Lifts.lean#L17) carry both static charges at every time and the two insertions at the cut. The identity even permits unrestricted columns, so every prescribed cycle is included. |

## Defects and finite majorization

The normalization convention (`draft-sections.tex`, line 1356) requires $W_c(0)\ne0$ and $\widehat V_u(0)\ne0$. These are local conditions. They do not assume a nonzero interacting partition function. The [Fourier transform](../PolymerGas/Fourier.lean#L27) has the negative forward sign and symmetric normalization.

| Draft | Lean | Comparison |
|---|---|---|
| 3.1 (`draft-sections.tex`, line 1432) | [Gas.dual_expansion](../PolymerGas/Gas/Local.lean#L152) | Both sums use unrestricted defects. The prefactor contains $W_c(0)$ and $\widehat V_u(0)/\sqrt N$. The electric label is evaluated at its negative. In $\Xi$ the character uses $q_e-e$ and the delta uses $D\phi+\vartheta(q_m-m)$. [raw_expansion](../PolymerGas/Gas/Local.lean#L95) covers the unnormalized formula even at a zero denominator. |
| 3.2 (`draft-sections.tex`, line 1564) | [Gas.closed](../PolymerGas/Gas/Closed.lean#L103) | The denominator includes the cardinality of the differential kernel. The two class equivalences in the same file identify the boundary-difference conditions with cycles of the prescribed classes for cycle backgrounds. The phase is minus the canonical linking of $m-q_m$ and $e-q_e$. No primality assumption. |
| 3.3 (`draft-sections.tex`, line 1806) | [Gas.fourier_resolved](../PolymerGas/Gas/Resolved.lean#L68) | Prime $N$ as stipulated. Both character sums, both cardinality factors and both negative background character signs are present. [orderedSector](../PolymerGas/Gas/Resolved.lean#L50) includes the negative background linking. [Activities](../PolymerGas/Gas/Phases.lean#L31) have positive single-body phases and negative mixed linking. The [tuple product](../PolymerGas/Gas/Mixed.lean#L32) counts each pair once, with one $1/n!$ in the ordered sum, including the empty tuple. |
| 4.1 (`low-activity-section.tex`, line 51) | [Gas.finite_volume_majorant](../PolymerGas/Gas/Majorant.lean#L73) | The fixed-background modulus bound works for every allowed modulus. Only the sector clause has a prime instance. [SectorBound](../PolymerGas/Gas/Majorant.lean#L55) ranges over every admissible pairing and both characters. The right side is the product of positive family sums with the actual absolute polymer weights. |

Two apparent extra premises in 3.3 and 4.1 have concrete justifications. [LocalRows](../PolymerGas/Gas/Closures.lean#L23) follows because two nonzero entries in one boundary row witness a common face in both closures. This implication allows cancellations and requires no degree bound. [linkOfChoices and link_exists](../PolymerGas/Gas/Phases.lean#L55) realize the prescribed pairing and prove availability over the prime field. The theorem does not presuppose sector reconstruction.

## Pressure and thermal order

**Definition 4.2 (`low-activity-section.tex`, line 206).** The [source norm](../PolymerGas/Pressure/Sources.lean#L13) is the maximum over sites of the sum over both sets of nonconstant modes. Section 4 explicitly sets both zero modes to zero at lines 189–192 (`low-activity-section.tex`, line 189). The thermal sum over all modes agrees by `source_zero_extension`. The [extended region](../PolymerGas/Activity/Region.lean#L9) has the same $N\epsilon$ bound, duration, weak temperature inequality and strict field inequality, including the exponent $2\max(P,d-P)$. The [point](../PolymerGas/Point/Hybrid.lean#L21) and [square](../PolymerGas/Point/SquareRadius.lean#L12) bounds agree with the appendix (`low-activity-point.tex`, line 143), using the respective infinite-lattice graph degrees. The square threshold depends on $\beta$ and works at every positive $\beta$.

**Theorem 4.3(i) (`low-activity-section.tex`, line 318) — [Pressure.low_activity_region](../PolymerGas/Pressure/Main.lean#L29).** The review expanded all fields of `NeutralPressure`.

- For $P=1$ use the lower bound $A$ on $K$, and for $d-P=1$ use it on $J$. Taking $A$ equal to the relevant minimum gives the manuscript's $x=e^{-\beta A}$. The common upper bound $B$ gives its $q$. The endpoint cutoff is $M\ge1$. For two extended species the cutoff is exactly $\lfloor\beta/\tau\rfloor$. The estimates are uniform over arrays obeying the fixed bounds and threshold. A volume-dependent sequence approaching the boundary of the source region without a common margin would require a separate uniformity argument.
- [Thermodynamic and StableVolumes](../PolymerGas/Pressure/Family.lean#L28) choose a larger radius and common constants before the large-volume cutoff, arrays and mesh. [Stability](../PolymerGas/Pressure/Stability.lean#L12) and [MeshBound](../PolymerGas/Pressure/MeshGap.lean#L14) give nonvanishing, the real-at-zero branch with exponential equal to the trace, holomorphy and the pressure bound for finite and quantum traces. [AbsoluteLog](../PolymerGas/Pressure/LogSeries.lean#L23) gives summability of tuple masses and the sum of the regrouped series with its finite reference term restored. Each family specifies its series.
- Only the spatial limit uses repeated data. [PeriodicConvergence](../PolymerGas/Pressure/RepeatPressure.lean#L19) uses multiples of an arbitrary positive period. [UniformJoint](../PolymerGas/Pressure/UniformJoint.lean#L14) and [ComplexLimits](../PolymerGas/Pressure/ComplexLimits.lean#L15) give the joint limit, both iterated limits, local uniformity and holomorphy. The product filter imposes no relative growth rate.

**Theorem 4.3(ii) (`low-activity-section.tex`, line 348) — [Activity.Bounds](../PolymerGas/Activity/Suppression.lean#L13).** Subject to the block choice identified above, both estimates match. The [retained support](../PolymerGas/Cubical/BlockSite.lean#L49) omits a covered vertical site in the same block from the size. The history retains its labels. [Small](../PolymerGas/Activity/LocalChain.lean#L14) uses the strict cutoff $8|A|<L$. [Trace weights](../PolymerGas/Activity/TraceWeights.lean#L16) and the [pair phase](../PolymerGas/Activity/PairPhase.lean) use the physical coefficients. For tuple length $r=n+1$ the [marked term](../PolymerGas/Cluster/Marked.lean#L16) has $1/n!$ and the tail has $1/(n+1)!$. Repetitions are counted. The marked bound is $|z_A|e^{2|A|}$ and the tail holds at every integer threshold including zero, with $C=2^{d+1}$. Neither requires repeating couplings.

**Theorem 4.4(i) (`low-activity-section.tex`, line 467) — [Thermal.thermal_defects](../PolymerGas/Thermal/Defects.lean#L31).** Set $k=P-2$, $q=d-P-2$, $D=d$. This exhausts the stated degree range. The [event](../PolymerGas/Thermal/ComponentEvent.lean#L25) is the union over the two measured species. [DefectBounds](../PolymerGas/Thermal/Defects.lean#L14) bounds its probability by $K L^{d+1}e^{-cr}$ for every positive integer size. [WindingRate](../PolymerGas/Thermal/WindingRate.lean#L24) includes positivity and both inequalities for the negative logarithm, with powers $k+1=P-1$ and $q+1=d-P-1$. At fixed admissible $\epsilon$ the volume cutoff and tail constants are independent of $\beta$. The log upper constant uses $\beta$ and the fixed coupling bounds through [sheetRate](../PolymerGas/Thermal/SheetRate.lean#L12) and $1/(2\tau)$. It is independent of $L,M$.

**Theorem 4.4(ii) (`low-activity-section.tex`, line 495) — [Thermal.thermal_order](../PolymerGas/Thermal/Main.lean#L15).** Given any sublinear range sequence and positive tolerance, the eventual cutoff precedes the admissible data, temperature and mesh. Both parts hold for the [normalized Gibbs and symmetric states](../PolymerGas/Thermal/StateLimit.lean#L16) with the prescribed mesh floor. The source condition in [HermitianData](../PolymerGas/Pressure/Deletion.lean#L13) is conjugacy under mode negation. No periodicity is assumed.

The [circuit class](../PolymerGas/Thermal/Circuit.lean#L16) permits arbitrary finite local ancillary dimensions, mixed site products and a unitary satisfying the backward support condition, with discarding expressed by equality against every physical observable. There is no fixed depth cap. The [distance](../PolymerGas/Thermal/CircuitDistance.lean#L13) is the infimum of half the trace norm over a convex hull. [Scope](../audit/Scope.lean#L72) shows that closure leaves this infimum unchanged. [Range](../PolymerGas/Thermal/TorusTube.lean#L12) is an integer radius in the periodic supremum metric on cell bases. Rounding up and a fixed lattice metric conversion preserve sublinearity. The comparison uses the usual finite-dimensional circuit interpretation.

## Duality

| Draft | Lean | Comparison |
|---|---|---|
| 5.1 (`draft-sections.tex`, line 1936) | [Duality.fixed_charge](../PolymerGas/Duality/Fourier.lean#L86) | The raw equality allows arbitrary weights, swaps the charges and divides each side by the correct power of $\sqrt N$. [checkW and checkV](../PolymerGas/Duality/Paired.lean#L15) evaluate the transforms at $-x$ and $x$ respectively. Only the normalized clause requires the two local nonzero conditions. Its denominator is the same prefactor times kernel cardinality as in 3.2. |
| 5.2 (`draft-sections.tex`, line 2055) | [SpatialPair.trotter](../PolymerGas/Duality/Trotter.lean#L54) | Raw equality at every positive $M$. [ofDual](../PolymerGas/Duality/Grading.lean#L53) constructs the spatial witness. With $P=p+1$ and $\check P=s+1$, [fieldPair and fluxPair](../PolymerGas/Duality/Pair.lean#L23) exchange horizontal and vertical cells. [Time](../PolymerGas/Duality/Time.lean#L9) gives $(i,i-1)$ in odd dimension and $(-i,-i)$ in even dimension, including $M=1$. Couplings swap and modes use $(-1)^{\check P}$ on $h$ and $(-1)^P$ on $g$. No source reality or nonvanishing hypothesis. |

## Spatial transition and Wilson observables

**Theorem 6.1 (`draft-sections.tex`, line 2504) — [Gauge.duncan_schweinhart](../PolymerGas/Gauge/DuncanSchweinhart.lean#L39).** The result constructs [MiddleInput](../PolymerGas/Gauge/Middle.lean#L23) with prime $N$ and oddness inside each field. The degree is $P=p+1$, ambient dimension $2(P+1)$ and side $n+3$. [Extension](../PolymerGas/Gauge/Extension.lean#L53) uses the full lower skeleton, extends open cycles by zero and projects to ambient homology. [RandomCluster](../PolymerGas/Gauge/RandomCluster.lean#L12) weights the Bernoulli product by $N^{b_P(Y)}$. The [fixed-probability audit](../audit/Scope.lean#L25) verifies both directions of the parameter conversion $x=1-e^{-t}$. Each fixed $0<x<1$ is covered. Below $\sqrt N/(1+\sqrt N)$ the nonzero-image probability tends to zero. Above it the full-image probability tends to one. This is the positive finite-temperature specialization in the draft. The type makes no assertion at equality, at $x=0,1$ or for a volume-dependent parameter.

**Theorem 6.2 (`draft-sections.tex`, line 2583) — [Gauge.spatial_transition_of_odd_prime](../PolymerGas/Gauge/SectionSix.lean#L12).** The type has no `ds` premise. In dimension $2(s+2)$ the magnetic degree is $s+1$ and the electric degree is $s+3$, covering the two cases under $1\le P\le d-1$. Each twist can vary arbitrarily with size subject to closure and nontriviality. Both costs tend to zero below $\log(1+\sqrt N)$ and to positive infinity above it. Both winding probabilities vanish above it.

The absent opposite couplings deserve a check. [spatial_twist](../PolymerGas/Gauge/Limits.lean#L19) and [electric_cost_trace](../PolymerGas/Gauge/ElectricMiddle.lean#L35) identify the exponentials of the costs with the decorated trace ratios for arbitrary opposite coupling arrays. [winding_measurement](../PolymerGas/Gauge/Components.lean#L47) and [electric_reading](../PolymerGas/Gauge/ElectricEvent.lean#L62) identify the probabilities with the relevant sums of Gibbs measurement outcomes. These identities explain why the reduced quantities have no remaining dependence on those arrays. The event tests an individual component, even when the total class is zero.

**Proposition 6.3 (`draft-sections.tex`, line 2788) — [Gauge.toric_gauge_consequences_of_odd_prime](../PolymerGas/Gauge/SectionSix.lean#L38).** The class and exhaustive list can vary with size and are supplied before the open configuration. The second slice is at $\lfloor L/2\rfloor$. [Selection](../PolymerGas/Gauge/Selection.lean#L10) chooses the first admissible pair or the first pair on failure and proves that listings exist. [slab_iff](../PolymerGas/Gauge/Slabs.lean#L52) gives both directions of the projected-image criterion. [joint_phase](../PolymerGas/Gauge/Wilson.lean#L30) identifies the uniform flat-field mean with the conditional mean. Both single means vanish for every open set. [twoSlabLimits](../PolymerGas/Gauge/Toric.lean#L28) includes both the event probability and the complex joint Wilson expectation. The fallback is accounted for in the limit, without assuming a finite-size equality between those quantities.

The last clause covers every representative differing from [productFlux](../PolymerGas/Gauge/SlabTwist.lean#L31) by a coboundary. The union ranges over all classes with nonzero evaluation. Although the combined result also takes the class and list used in part (i), the separate [product_twist](../PolymerGas/Gauge/FiniteWilson.lean#L39) needs neither of them nor a limit hypothesis. The original conditional proofs remain available. The strengthened declarations supply `duncan_schweinhart` internally.

## Appendix B

| Draft | Lean | Comparison |
|---|---|---|
| B.1 (`draft-sections.tex`, line 3401) | [Dual.intertwine](../PolymerGas/Geometry/Dual.lean#L105) | The first and third clauses use the same proof. In the manuscript's oriented bases, $\vartheta$ and $\theta^\sharp$ have the same coordinate map, and the transpose of the coboundary is the boundary. The review checked a separate Lean statement with both matrix transposes written explicitly, reducing them by `Matrix.transpose_transpose`. All three identities follow. |
| B.2 (`draft-sections.tex`, line 3437) | [Dual.complexIso](../PolymerGas/Geometry/Dual.lean#L118) | The degreewise maps are linear equivalences by construction. The theorem gives both the forward and inverse chain-map equations in complementary grading. |
| B.3 (`draft-sections.tex`, line 3587) | [Dual.linking](../PolymerGas/Geometry/Linking.lean#L125) | The [extended form](../PolymerGas/Geometry/Linking.lean#L64) has the manuscript's three terms. The difference factors bilinearly through both projected classes with the two filling operators fixed. Hence it vanishes if either cycle bounds. The first conjunct proves the canonical two-boundary value for arbitrary fillings over a commutative ring, independently of whether sections exist. This includes composite moduli. |
