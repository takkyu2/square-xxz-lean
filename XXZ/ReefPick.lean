module

public import XXZ.ReefAverage

/-!
# One common child choice reduces area by a factor of four
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N} {h : Split p q}

variable (h : Split p q) (A : q.Blocks → Prop) (f : p.Blocks → α)

theorem pick : ∃ b, 4*area q A (sample h f b) ≤ area p (A ∘ h.up) f := by
  have he : ∑ b, area q A (sample h f b) ≤ 2 * area p (A ∘ h.up) f := by
    unfold area
    rw [sum_comm,Finset.mul_sum]
    exact sum_le_sum fun d _ => direction h A f d
  obtain ⟨b,_,hb⟩ := exists_min_image (univ : Finset Bit) (fun b => area q A (sample h f b))
    univ_nonempty
  have ht := sum_le_sum hb
  rw [sum_const,card_univ,bit_count,smul_eq_mul] at ht
  exact ⟨b,by omega⟩

end XY.Square.Reef
