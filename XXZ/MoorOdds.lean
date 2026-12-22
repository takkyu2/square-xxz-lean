module

public import XXZ.MoorLoss

/-!
# Combining four simultaneous estimates and two neighborhoods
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

variable [NeZero H] [NeZero z] {h : p.t.width=z*H} {l : ℕ}

def fee (a : ℝ) := Dock.pairRate (Dock.pairRate (Dock.padRate (Dock.padRate a)))

theorem fee_nn (ha : 0 ≤ a) : 0 ≤ fee a :=
  Dock.pair_nonneg (Dock.pair_nonneg (Dock.pad_nonneg (Dock.pad_nonneg ha)))

theorem padded {P : p.Blocks → Story L N → Prop} (ha : 0 ≤ a)
    (h : Rare M.weight M.norm (Dock.padRate a) P) :
    Rare M.weight M.norm a (pad p P) := by
  apply Dock.pad M.hw M.hz ha
  exact h.restrict M.hw M.hz le_rfl (fun _ _ hi => (mem_filter.mp hi).2)

theorem odds (ha : 0 ≤ a)
    (h₁ : Rare M.weight M.norm (fee a) (fun _ : p.Blocks => fun u => ¬Harbor.light M.mesh c u))
    (h₂ : Rare M.weight M.norm (fee a) (fun i u => ¬Spar.found p l i u))
    (h₃ : Rare M.weight M.norm (fee a) (shallow h M.e))
    (h₄ : Rare M.weight M.norm (fee a) (fun i u => ¬clear h i u)) :
    Rare M.weight M.norm a (pad p (pad p (fault h M c l))) := by
  apply padded ha
  apply padded (Dock.pad_nonneg ha)
  have he := h₁.either h₂ M.hw M.hz (fee_nn ha)
  have hf := h₃.either h₄ M.hw M.hz (fee_nn ha)
  apply (he.either hf M.hw M.hz ?_).restrict M.hw M.hz _ (fun _ _ => id)
  · unfold fee Dock.pairRate
    linarith [Dock.pad_nonneg (Dock.pad_nonneg ha),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  unfold fee Dock.pairRate; linarith

end XY.Square.Moor
