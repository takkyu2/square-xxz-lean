module

public import XXZ.DawnLoss

/-!
# Separation of all child visits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {b : Layout L N} {B : Chart b p J} {l : ℕ}
  {v : I → r.Blocks} {h : Split p q} {d : Split q r} {k : I → Bool → Place × J}

def sub (h : Split p q) (d : Split q r) (v : I → r.Blocks) (k : I → Bool → Place × J)
    (i : I × Bool) := face h d (v i.1) (k i.1) i.2

omit [Fintype I] [Fintype J] in
theorem sub_sep (hv : Separate r v) (hk : ∀ i, (B.grow h d).ok (v i) (k i)) :
    Separate p (sub h d v k) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hh hm
  by_cases he : i = j
  · subst j
    cases x <;> cases y
    · exact hh rfl
    · exact (hk _).2 hm
    · exact (hk _).2 hm.symm
    exact hh rfl
  exact hv he (((hk i).1 x).1.inherit ((hk j).1 y).1 hm)

theorem losses_le (R : b.Blocks → Story L N → Prop) (a : Component u) (T : Finset b.Blocks) :
    losses b R u a T ≤ T.card := by
  rw [losses,show (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) by simp]
  exact sum_le_sum fun _ _ => by split <;> norm_num

theorem losses_nn (R : b.Blocks → Story L N → Prop) (a : Component u) (T : Finset b.Blocks) :
    0 ≤ losses b R u a T :=
  sum_nonneg fun _ _ => by split <;> norm_num

end XY.Square.Dawn
