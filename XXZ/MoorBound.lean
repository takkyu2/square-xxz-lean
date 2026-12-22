module

public import XXZ.MoorSize

/-!
# The total charge is bounded by the number of available bands
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero H] [NeZero z] {h : p.t.width=z*H} {w : Fin z}
  {P : Mark L N → Prop} {v : Mark L N}

theorem total (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B) (h : p.t.width=z*H) (c : ℝ)
    (u : Story L N) (P : Mark L N → Prop) :
    ∑ v, charge h M B c u P v ≤ 2*(B:ℝ)^3*(seats h M u P).card := by
  let V := (seats h M u P).biUnion (chair h M u P)
  have hh : V.card ≤ (seats h M u P).card * (2*B^2) := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => chair_size hp h u P x
  have hv : (V.card:ℝ) ≤ (seats h M u P).card * (2*(B:ℝ)^2) := by exact_mod_cast hh
  have he : ∀ v ∈ univ, v ∉ V → charge h M B c u P v = 0 := by
    intro v _ hn
    exact ite_eq_right (fun ha => hn (take_seat hp hb ha.2))
  rw [← sum_subset (subset_univ V) he]
  refine le_trans (b:=∑ _ ∈ V, (B:ℝ)) (sum_le_sum fun v _ => ?_) ?_
  · unfold charge;split <;> simp
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) B)]

theorem dark (hn : ¬Harbor.light M.mesh c u) :
    ∑ v, charge h M B c u P v = 0 := by simp [charge,hn]

end XY.Square.Moor
