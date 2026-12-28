# Using the library beyond homological codes

The following import paths work in the pinned project. In a downstream Lake project with the same toolchain, pin the Git revision you verified. The Lake package is named `polymerGas` and the Lean namespace is `PolymerGas`. Prefer the narrowest useful import.

## Start with two generators that need not commute

```lean
import PolymerGas.Pressure.LieProduct

#check PolymerGas.Pressure.products_same_tangent
#check PolymerGas.Pressure.lie_product
```

The [Lie–Trotter product formula](../PolymerGas/Pressure/LieProduct.lean#L27) proves convergence of $(\exp(x/n)\exp(y/n))^n$ to $\exp(x+y)$ in a complete real normed algebra with unit of norm one. The earlier lemma only needs two curves through the identity with the same derivative at zero. These files have no dependency on quantum codes.

## More entry points

Use the declaration name after `#check PolymerGas.` and prefix the import below with `PolymerGas.`.

| Application | Import | Declaration and scope |
|---|---|---|
| Complex analysis | `Pressure.Vitali` | [Pressure.slice_cauchy](../PolymerGas/Pressure/Vitali.lean#L33) extends uniform Cauchy control in an auxiliary index from a real slice to smaller closed balls, assuming an eventual uniform bound, holomorphy and the specified space and slice conditions. |
| Boolean Fourier analysis | `Percolation.Bonami` | [Percolation.bonami](../PolymerGas/Percolation/Bonami.lean#L67) bounds the fourth moment by $9^k$ times the squared second moment on a fair finite Boolean cube with Fourier degree at most $k$. |
| Influences | `Percolation.Transfer` | [Percolation.dependent_influence_bound](../PolymerGas/Percolation/Transfer.lean#L12) gives an explicit cutoff-dependent inequality for monotone indicators under strictly positive log-supermodular weights. See also the [fair cube](../PolymerGas/Percolation/FairInfluence.lean#L32). |
| Statistical mechanics | `Cluster.Expansion` | [Cluster.kp_expansion](../PolymerGas/Cluster/Expansion.lean#L28) gives a convergent logarithm, nonvanishing, a marked bound and exponential tails for finite polymer types, complex symmetric interactions with $\lvert 1+\zeta\rvert\leq1$ and the stated KP criterion. |
| Finite Fourier duality | `Gas.Affine` | [Gas.annihilator](../PolymerGas/Gas/Affine.lean#L68) identifies the annihilator of a kernel with the image of a specified adjoint for finite free modules over `ZMod N`. This includes composite moduli. |
| Quantum information | `Thermal.Uncertainty` | [Thermal.outcome_uncertainty](../PolymerGas/Thermal/Uncertainty.lean#L46) bounds a sum of outcome probabilities by $1+1/\sqrt N$ for a density matrix and the specified unitary Weyl pair of period dividing N. |
| Homological percolation | `Gauge.DuncanSchweinhart` | [Gauge.duncan_schweinhart](../results/6.1.md) constructs the two strictly off-critical limits. Read [MiddleInput](../PolymerGas/Gauge/Middle.lean#L23) for the exact specialization. |

These are existing entry points. The list makes no priority claim about what other Lean libraries contain.
