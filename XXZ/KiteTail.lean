module

public import XXZ.KiteVolume

/-!
# Exponential rate proportional to width times squared tolerance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable [NeZero n] [NeZero B] {M : Board L N}

theorem expense {w r : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (ha : 10^12 ≤ a^2*r) :
    w+w*r^3*(64*(3*(a/(10^6*r^2))*r)^2)+w -
      w*r^3*(a/(10^6*r^2))*(a/128) ≤ -(4*(a^2*r/10^10)*w) := by
  rw [show w*r^3*(64*(3*(a/(10^6*r^2))*r)^2) = w*(576*a^2*r/10^12) by
        field_simp; ring,
      show w*r^3*(a/(10^6*r^2))*(a/128) = w*a^2*r/128000000 by
        field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left ha hw,hw]

theorem tail (h : Scale L N n B β d a) (hp : Sleet.Fits p n B)
    {G : Film L N → ℝ} {P : Film L N → Prop} (hc :
    Cost (Frost.law (1/2) (1+d) β N) (Crown.moment (1/2) (1+d) 0 β L)
      (Sleet.price β L 64 (3*probe B a*B) + size p)
      (fun v => β*volume L*probe B a*G v)) (he : ∀ v, P v → a/128 ≤ G v) :
    event (Frost.law (1/2) (1+d) β N) P ≤
      Crown.moment (1/2) (1+d) 0 β L * Real.exp (-(4*rate B a*size p)) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : 2*(1/2:ℝ) < 1+d := by linarith [h.axis]
  have hy : 0 < probe B a := by have := h.low;unfold probe; positivity
  have hv := volume_pos L
  have hf := h.heat
  refine (hc.tail (fun v => cycle_nn ht hk (dtpos hf N).le v) P (s:=β*volume L*probe B a*(a/128))
    (fun v hh => mul_le_mul_of_nonneg_left (he v hh) (by positivity))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Crown.moment_pos ..).le
  rw [Real.exp_le_exp,Sleet.price,volume_eq h.toLab hp]
  refine le_trans ?_ (expense hb (show 0 ≤ size p by unfold size; positivity) h.large)
  exact sub_le_sub (add_le_add (add_le_add (volume_le h hp) le_rfl) le_rfl) le_rfl

end XY.Square.Kite
