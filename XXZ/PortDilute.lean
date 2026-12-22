module

public import XXZ.PortTest

/-!
# Small multiples of a moment estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem under (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x ≤ Z) (P : X → Prop) :
    Ridge.Limit w Z P (fun _ => 0) := by
  apply Ridge.limit_iff.mpr
  refine le_trans (sum_le_sum fun x _ => ?_) ht
  simp only [Real.exp_zero,mul_one]
  split <;> simp [hw]

theorem thin (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x ≤ Z)
    (hc : Sleet.Cost w Z C f) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hg : ∀ x, g x ≤ a*f x) (hs : a*C ≤ c) :
    Sleet.Cost w Z c g := by
  have hf := (Ridge.off hw hc (fun _ => True)).mix (under hw ht _) hw
    ha (sub_nonneg.mpr hb) (by ring)
  have hh : Ridge.Limit w Z (fun _ => True) (fun x => g x-c) := by
    refine hf.le hw (fun x h => h) (fun x _ => ?_)
    linarith [hg x]
  simpa [event,Sleet.Cost] using (Ridge.shift.mp hh)

theorem half (hw : ∀ x, 0 ≤ w x) {P : X → Prop}
    (hf : Ridge.Limit w Z P f) (hg : Ridge.Limit w Z P g) {h : X → ℝ}
    (hh : ∀ x, P x → 2*h x ≤ f x + g x) : Ridge.Limit w Z P h :=
  (hf.mix hg hw (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).le hw (fun _ h => h) (fun x hx => by linarith [hh x hx])

end XY.Square.Port
