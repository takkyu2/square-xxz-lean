module

public import XXZ.MoorJob

/-!
# Charging the full passage to a single eligible visit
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

def earned (h : p.t.width=z*H) (M : Board L N) (u : Story L N) (P : Mark L N → Prop)
    (v : Mark L N) := ∃ w, ∃ D : Job h M u (loc p v) w P, D.origin = v

def charge (h : p.t.width=z*H) (M : Board L N) (B : ℕ) (c : ℝ) : Keel.Test L N :=
  fun u P v => if Harbor.light M.mesh c u ∧ earned h M u P v then (B:ℝ) else 0

theorem positive (h : p.t.width=z*H) (M : Board L N) (B : ℕ) (c : ℝ)
    (u : Story L N) (P : Mark L N → Prop) (v : Mark L N) :
    0 ≤ charge h M B c u P v := by unfold charge; split <;> positivity

theorem support (h : p.t.width=z*H) (M : Board L N) (B : ℕ) (c : ℝ)
    (u : Story L N) (P : Mark L N → Prop)
    (hl : Harbor.light M.mesh c u) {k l : ℕ}
    (hk : k < l) (hv : earned h M u P (Tide.visit M.r.parity u v k)) :
    (B:ℝ) ≤ Tide.value M.r.parity u v l (charge h M B c u P) := by
  rw [Tide.value_sum]
  exact le_trans (le_of_eq (show (B:ℝ) =
    charge h M B c u P (Tide.visit M.r.parity u v k) by
      rw [charge,ite_eq_left (And.intro hl hv)]))
    (single_le_sum (f:=fun j => charge h M B c u P (Tide.visit M.r.parity u v j))
      (fun _ _ => positive ..) (mem_range.mpr hk))

end XY.Square.Moor
