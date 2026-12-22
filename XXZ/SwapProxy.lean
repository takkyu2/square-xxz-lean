module

public import XXZ.SwapShort
public import XXZ.ToggleCols

/-!
# Local insertion and deletion sites under the squared ground law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}
  {σ τ : Config (Site L)} {T : Finset (Site L)} {q : ℝ}

def Has (ψ : Wave (Site L)) (δ : ℝ) (T : Finset (Site L)) (v : Bool) (σ : Config (Site L)) :=
  ∃ i ∈ T, δ < Shear.rate ψ σ i v

structure Sparse (ψ : Wave (Site L)) (δ : ℝ) (T : Finset (Site L)) : Prop where
  magnet : ∀ i ∈ T, 8*δ ≤ (ev ψ (ladder i false)).re
  cross : ∀ i ∈ T, ∑ j ∈ T, (ev ψ (W i * W j)).re ≤ 2

theorem Sparse.sure (hr : Sparse ψ δ T) (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ) (v : Bool) :
    Sure ψ (Real.exp (-((8*δ)^2/24)*T.card)) (Has ψ δ T v) := by
  intro S hS
  apply Shear.sparse_rate ht hk hh hg (by positivity) hr.magnet hr.cross v S
  intro σ hσ i hi
  rw [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact le_of_not_gt fun hi' => hS σ hσ ⟨i,hi,hi'⟩

theorem rich (hd : 0 < δ) {v : Bool} (hr : δ < Shear.rate ψ σ x v) :
    σ x = v ∧ ‖ψ σ‖ ≤ δ⁻¹ * ‖ψ (toggle x σ)‖ := by
  rw [Shear.rate,ladder_apply] at hr
  split at hr
  next he =>
    refine ⟨he,?_⟩
    rw [toggle,he,le_inv_mul_iff₀ hd]
    exact (lt_div_iff₀ (show 0 < ‖ψ σ‖ from lt_of_le_of_ne (norm_nonneg _) fun hz =>
      by simp [← hz] at hr; linarith)).mp hr |>.le
  next => simp at hr; linarith

theorem after (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hx : σ x = true) (y : Site L) :
    Shear.rate ψ σ y false ≤ Shear.rate ψ (toggle x σ) y false := by
  have h₀ : toggle x σ x = false := by simp [toggle,hx]
  have hm := Shear.insert_mono (Upper.source_law ht.le hk hh (hg.modulus ht.le hh.le))
    (Upper.everywhere ht.le hh hg) h₀ y
  refine le_trans (le_of_eq ?_) hm
  change Shear.insertRatio ψ σ y = _
  congr 1
  funext i
  by_cases he : i = x
  · subst i
    simp [hx]
  simp [he,toggle]

theorem turn_flip (h : σ x = σ y) :
    turn x y (toggle x σ) = toggle y σ := Selection.toggle_flip x y σ h

def lift (x y : Site L) := (flipPerm x).trans (flipPerm y)

theorem lift_eq (x y : Site L) (σ : Config (Site L)) :
    lift x y σ = toggle y (toggle x σ) := rfl

theorem lift_out (hx : σ x = true) (hy : σ y = false) :
    lift x y σ = turn x y σ := by
  have hn : y ≠ x := by rintro rfl; simp [hx] at hy
  have he : toggle x σ x = toggle x σ y := by simp [toggle,hx,hy,hn]
  rw [lift_eq,← turn_flip he,toggle_twice]

def Ready (ψ : Wave (Site L)) (c : ℝ) (x : Site L) (σ : Config (Site L)) (y : Site L) :=
  toggle x σ y = false ∧ ‖ψ σ‖ ≤ c * ‖ψ (lift x y σ)‖

theorem prepare (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ) (hx : σ x = true)
    (hc : ‖ψ σ‖ ≤ c * ‖ψ (toggle x σ)‖) (hc' : 0 ≤ c)
    (hy : δ < Shear.rate ψ σ y false) :
    Ready ψ (c*δ⁻¹) x σ y := by
  obtain ⟨h₀,he⟩ := rich hd (hy.trans_le (after ht hk hh hg hx y))
  refine ⟨h₀,?_⟩
  rw [mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left he hc')

theorem removal (hc : Control ψ a p) (hd : 0 < δ)
    (hw : ∀ y ∈ T, ∃ n, Walk univ n y x ∧ 2*n ≤ m)
    (hs : Sure ψ q (Has ψ δ T true)) :
    Sure ψ (q+T.card*(δ⁻¹^2*((4*a^2)^m*p)))
      (fun σ => σ x = true → ‖ψ σ‖ ≤ (δ⁻¹*a^m)*‖ψ (toggle x σ)‖) := by
  let P (y : Site L) (σ : Config (Site L)) :=
    ‖ψ σ‖ ≤ δ⁻¹*‖ψ (toggle y σ)‖ →
     ‖ψ (toggle y σ)‖ ≤ a^m*‖ψ (turn y x (toggle y σ))‖
  have hu : ∀ y ∈ T, Sure ψ (δ⁻¹^2*((4*a^2)^m*p)) (P y) := by
    intro y hy
    obtain ⟨n,hw,hn⟩ := hw y hy
    exact (hw.safe hc hn).sure.carry (flipPerm y) (inv_nonneg.mpr hd.le)
  apply (hs.mix (Sure.bunch T P hu)).mono le_rfl
  rintro σ ⟨⟨y,hy,he⟩,hs⟩ hx
  obtain ⟨hy',hb⟩ := rich hd he
  have hq := hs y hy hb
  rw [turn_flip (hy'.trans hx.symm)] at hq
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hd.le))

end XY.Square.SwapTail
