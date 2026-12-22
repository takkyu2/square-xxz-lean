module

public import XXZ.FerryAlign

/-!
# The signed coefficient of a marked strand
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

def mark (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool) (u : Story L N) :=
  aligned M.r.parity M.mesh u (M.selected W f u) (fun l => err M.p (M.inner W) f (M.hue u l))

theorem sum_mark (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool)
    (u : Story L N) :
    M.load W f u = ∑ z, dur M.r.parity z M.mesh * mark M W f u z :=
  align_sum ..

theorem mark_le (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool)
    (u : Story L N) (z : Mark L N) : |mark M W f u z| ≤ 2 := by
  by_cases h : M.inner W (loc M.p z)
  · simp only [mark,aligned,Cape.err,ite_eq_left h]
    unfold align
    split_ifs <;> simp only [mul_one,mul_neg,mul_zero,abs_zero,abs_neg] <;>
      first | exact (abs_sub ..).trans ((add_le_add (val_bounded _) (val_bounded _)).trans_eq (by norm_num))
            | norm_num
  simp [mark,aligned,Cape.err,h]

theorem active (h : mark M W f u z ≠ 0) :
    M.inner W (loc M.p z) ∧ loopAt u z ∈ M.selected W f u ∧
      M.hue u (loopAt u z) ≠ f (loc M.p z) := by
  unfold mark aligned align Cape.err at h
  by_cases hi : M.inner W (loc M.p z)
  · by_cases ht : loopAt u z ∈ M.selected W f u
    · exact ⟨hi,ht,fun he => h (by simp [hi,he])⟩
    simp [ht] at h
  simp [hi] at h

end XY.Square.Ferry
