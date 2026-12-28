import PolymerGas.Cubical.BlockRows

/-! Local filling of small polymers in the original fine complex. Only
the count is coarse. Both the cycle and its filling retain fine labels. -/
namespace PolymerGas.Cubical.Grid
open Spacetime
noncomputable section

variable {N d L M m : ℕ} [NeZero N] [NeZero L] [NeZero M] [NeZero m]
    {X : Cellular (ZMod N)} (G : Grid X d L) (T : TimeBlocks M m) (incoming : Bool) {p : ℤ}

abbrev BlockPolymer (p : ℤ) :=
  (G.fineContact T incoming (p+1)).Polymer ((product X M).bd p)

def LocalFilling (p : ℤ) (z : Spacetime.Col X (p+1) M) : Prop :=
  ∃ (B : Box d L) (W : Window m) (y : Spacetime.Col X (p+1+1) M),
    (∀ i, (B i).width = 2 * G.size T incoming z + 2) ∧
    blockCount W ≤ 2 * G.size T incoming z + 2 ∧
    Supported (G.zone T incoming B W (p+1)) z ∧
    Supported (G.zone T incoming B W (p+1+1)) y ∧
    (product X M).boundary (p+1) y = z

theorem small_filling (z : G.BlockPolymer T incoming p)
    (hs : 8 * G.size T incoming z.val < L) (hp : 0 < p+1+1)
    (ht : 1 < p+1+1 ∨ 2 * G.size T incoming z.val + 2 < m) :
    G.LocalFilling T incoming p z.val := by
  obtain ⟨B,W,hw,hb,hz⟩ := G.small_zone T incoming z.property.2.1
    (G.history_connected T incoming z.property.2.2) hs
  have he : PositiveExact X (G.region B) := G.exactOn B
  have hc : (product X M).boundary p z.val = 0 := z.property.1
  cases W with
  | none =>
    change m ≤ 2 * G.size T incoming z.val + 2 at hb
    have hq := ht.resolve_right (not_lt.mpr hb)
    obtain ⟨y,hy,eq⟩ := circle_filling he hq z.val hc hz
    exact ⟨B,none,y,hw,hb,hz,hy,eq⟩
  | some I =>
    obtain ⟨y,hy,eq⟩ := strip_filling he (T.fine incoming I) hp z.val hc hz
    exact ⟨B,some I,y,hw,hb,hz,hy,eq⟩

theorem small_component (x : Spacetime.Col X (p+1) M) (hx : (product X M).boundary p x = 0)
    (a : Spacetime.Cell X (p+1) M) (ha : x a ≠ 0)
    (hs : 8 * G.size T incoming ((G.fineContact T incoming (p+1)).piece x a) < L)
    (hp : 1 < p+1+1) :
    G.LocalFilling T incoming p ((G.fineContact T incoming (p+1)).piece x a) :=
  G.small_filling T incoming
    (Gas.Contact.component (G.block_rows T incoming p) ⟨x,hx⟩ ⟨a,ha⟩) hs (by omega) (.inl hp)

end
end PolymerGas.Cubical.Grid
