module

public import XXZ.BuoySub

/-!
# Accounting for images with their supplied sets of loops
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {Y : ∀ v : Story L N, Finset (Finset (Brook.Loop v))}

abbrev Decoder (p : Layout L N) :=
  ∀ v : Story L N, Finset (Brook.Loop v) → Story L N × Finset p.Blocks

def ledger (M : Board L N) (R : Decoder p)
    (Y : ∀ v : Story L N, Finset (Finset (Brook.Loop v)))
    (b : Story L N × Finset p.Blocks) :=
  ∑ v, ∑ T ∈ Y v, if R v T = b then M.weight v else 0

theorem nonneg (R : Decoder p) (b) : 0 ≤ ledger M R Y b := by
  refine sum_nonneg (fun v _ => sum_nonneg fun T _ => ?_)
  split
  · exact M.hw v
  exact le_rfl

theorem settle (M : Board L N) (R : Decoder p)
    (Y : ∀ v : Story L N, Finset (Finset (Brook.Loop v))) :
    ∑ b, ledger M R Y b = ∑ v, M.weight v * (Y v).card := by
  unfold ledger
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp [mul_comm]

theorem cover (R : Decoder p) {b} (M : Board L N)
    (he : ∀ v, E v → ∃ T ∈ Y v, R v T = b) :
    event M.weight E ≤ ledger M R Y b := by
  refine sum_le_sum fun v _ => ?_
  have hw (T : Finset (Brook.Loop v)) (_ : T ∈ Y v) :
      0 ≤ if R v T = b then M.weight v else 0 := by split <;> simp [M.hw]
  by_cases hv : E v
  · obtain ⟨T,hT,hR⟩ := he v hv
    exact (ite_eq_left hv).le.trans ((ite_eq_left hR).ge.trans (single_le_sum hw hT))
  rw [ite_eq_right hv]
  exact sum_nonneg hw

end XY.Square.Buoy
