module

public import XXZ.PoleRay

/-!
# Static and frequency dependent reflection tests on every centered ground state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder
open Dots Instrument Momentum Pulse.Axis

variable {L : ℕ} {t K u : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}

theorem positive_ground (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (a : Bool) (x : Site L) : ∃ φ, Ground t K (2*K) L φ ∧ ((line hl a x).pack φ).PosSemidef := by
  obtain ⟨v,hv⟩ := exists_ground t K (2*K) L
  let d := line hl a x
  have hg := first_ground hl ht hk hv.toField a x
  refine ⟨d.first v,⟨hg.unit,?_⟩,by rw [Cut.pack_first]; exact left_pos _⟩
  intro u hu
  have he := congrArg Complex.re hg.ev_zero
  have hb := hg.lower u
  rw [gap_zero_field,ev_shifted,hg.unit,mul_one,Complex.zero_re,sub_eq_zero] at he
  rw [gap_zero_field,ev_shifted,hu,mul_one] at hb
  exact he.le.trans (sub_nonneg.mp hb)

theorem static (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) {a : Bool} {x : Site L}
    {A B} (hw : Twins (line hl a x) A B) :
    0 ≤ (ev ψ (A * B)).re := by
  obtain ⟨φ,hf,hp⟩ := positive_ground hl ht.le hk.le a x
  rw [unique hl ht hk hf hg]
  exact hw.pos hp

theorem dynamic (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) {a : Bool} {x : Site L} (hu : 0 < u)
    {A B} (hw : Twins (line hl a x) A B) :
    0 ≤ (ev ψ (B * (filterOp (liftCost t K ψ) u * A))).re := by
  obtain ⟨φ,hf,hp⟩ := positive_ground hl ht.le hk.le a x
  have he : energy t K (2*K) L ψ = energy t K (2*K) L φ :=
    (hg.2 _ hf.1).antisymm (hf.2 _ hg.1)
  rw [unique hl ht hk hf hg,liftCost,he]
  exact pole_rp hl ht.le hk.le hf a x hp hu hw

end XY.Square.Poles
