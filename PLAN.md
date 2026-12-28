# Target register

The table covers the 16 primary results and supporting Corollary B.2.
Theorem 6.1 is a further proved result, linked below the table. Prefix the names
with `PolymerGas.`. For hypotheses and the printed Lean types use [the result index](RESULTS.md).
The anchors are LaTeX labels in the [companion draft](paper/draft.pdf).

| Target | Anchor | Declaration | Checks | Conclusion |
|---|---|---|---|---|
| B.1 | prop:intertwine | [`Dual.intertwine`](PolymerGas/Geometry/Dual.lean) | [Audit](audit/StageA.lean) | All three differential identities for the degree-reversing maps |
| B.2, supporting | cor:complexIso | [`Dual.complexIso`](PolymerGas/Geometry/Dual.lean) | [Audit](audit/StageA.lean) | Degreewise equivalences commute with the differentials |
| B.3 | prop:choice-dependence | [`Dual.linking`](PolymerGas/Geometry/Linking.lean) | [Audit](audit/StageA.lean) | At fixed fillings the change descends to homology. Both-boundary linking is canonical for every N |
| 2.1 | prop:spatial-WT | [`Quantum.spatialWT`](PolymerGas/Quantum/Logicals.lean) | [Audit](audit/StageB.lean) | Code preservation, both trivial actions, signed mixed commutator |
| 2.2 | eq:Z-0 | [`Trace.neutral`](PolymerGas/Trace/Neutral.lean) | [Audit](audit/Neutral.lean) | Neutral finite-M trace with the stated local weights |
| 2.3 | prop:spatially-decorated-spacetime | [`Trace.spatial`](PolymerGas/Trace/Spatial.lean) | [Audit](audit/Decorated.lean) | Spatial insertions, character and shift on the prescribed cut |
| 2.4 | prop:ZtwistedSpatial | [`Trace.background`](PolymerGas/Trace/Background.lean) | [Audit](audit/Decorated.lean) | Exact all-slice twists with the prescribed representatives and insertion order |
| 3.1 | prop:exact-local-defect-expansion | [`Gas.dual_expansion`](PolymerGas/Gas/Local.lean) | [Audit](audit/Local.lean) | Local normalized defect weights, prefactor and constrained cochain sum |
| 3.2 | prop:closed-defect-gas-fixed-charge | [`Gas.closed`](PolymerGas/Gas/Closed.lean) | [Audit](audit/Closed.lean) | Two class constraints and the linking phase of the differences |
| 3.3 | prop:fourier-resolved-polymer-gas | [`Gas.fourier_resolved`](PolymerGas/Gas/Resolved.lean) | [Audit](audit/Sectors.lean) | Prime-N sector reconstruction, including the background phase and ordered tuples |
| 4.1 | prop:finite-volume-majorant | [`Gas.finite_volume_majorant`](PolymerGas/Gas/Majorant.lean) | [Audit](audit/Majorant.lean) | Absolute majorization for each background and each allowed sector |
| 5.1 | prop:KW-fixed-charge-duality | [`Duality.fixed_charge`](PolymerGas/Duality/Fourier.lean) | [Audit](audit/Duality.lean) | Both raw and normalized identities with exact powers of N |
| 5.2 | thm:KW-Trotter-duality | [`Duality.SpatialPair.trotter`](PolymerGas/Duality/Trotter.lean) | [Audit](audit/Duality.lean) | Raw finite-M equality after the signed cell, coupling and mode maps |
| 6.2 | thm:spatial-twist | [`Gauge.spatial_transition_of_odd_prime`](PolymerGas/Gauge/SectionSix.lean) | [Audit](audit/SectionSix.lean) | Both off-critical free-energy limits and loss of winding in the ordered regime for both species |
| 6.3 | prop:toric-gauge-consequences | [`Gauge.toric_gauge_consequences_of_odd_prime`](PolymerGas/Gauge/SectionSix.lean) | [Audit](audit/SectionSix.lean) | Slab equivalence, conditional one-point identities, correlation limits and exact product-twist formula |
| 4.3 | thm:low-activity-region | [`Pressure.low_activity_region`](PolymerGas/Pressure/Main.lean) | [Audit](audit/NeutralPressure.lean) | Nonvanishing, holomorphic logarithm, pressure bounds, joint and iterated limits, both cluster estimates |
| 4.4 | thm:thermal-order | [`Thermal.thermal_order`](PolymerGas/Thermal/Main.lean) | [Audit](audit/ThermalOrder.lean) | Uniform component tail, two-sided winding rates and trace-distance separation for both state families |

**Cited 6.1** (`thm:DS-middle-torus`) is proved by [`Gauge.duncan_schweinhart`](PolymerGas/Gauge/DuncanSchweinhart.lean) with a [direct audit](audit/SectionSix.lean) and a [fixed-probability statement check](audit/Scope.lean). The original [transition implication](audit/Transition.lean) and [Wilson implication](audit/Wilson.lean) retain their own audits.
