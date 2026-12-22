module

public import XXZ.StrandCommute

/-!
# Local expansions of the two derivatives of a transfer defect
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

theorem Pack.one (n : ℕ) : Pack X n 1 1 := by
  exact .atom ∅ (by simp) (fun _ _ _ => Commute.one_right _) norm_one.le

theorem defect_pack (ha : 0 ≤ a) (hb : a ≤ 1) (f : J → X) (g : Y → X) :
    Pack X 2 2 (Cloud.defect a (Cloud.sample f false) (Cloud.sample g false)) := by
  refine ((Pack.scale (a:ℂ) (Pack.one _)).sub ((sample_pack f false).adj.mul
    (sample_pack g false))).bound ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  linarith only [hb]

theorem ladder_field (t K μ : ℝ) (hh : |h| ≤ 1) (x : Site L) (d : Bool) :
    Pack (Site L) 2 (8*magnitude t K μ) (adOp (ladder x d) (fieldOp t K μ h L)) := by
  have hp (e : XY.Square.Near.Edge L) :
      Pack (Site L) 2 (2*magnitude t K μ) (adOp (ladder x d) (Tower.edge t K μ h e)) := by
    refine .atom {e.1, dst e} card_le_two ?_ ((Tower.ladder_comm ..).trans
      (mul_le_mul_of_nonneg_left (term_le hh t K μ e.1 (dst e)) (by norm_num)))
    intro y hy b
    simp only [mem_insert,mem_singleton,not_or] at hy
    exact sub_eq_zero.mp (Tower.commute_out
      (Tower.local_ad (term_local t K μ h e.1 (dst e)) x d) hy.1 hy.2 b)
  rw [Tower.incident]
  apply (Pack.sum (s:=Tower.cut x) fun i _ => hp i).bound
  linarith only [mul_le_mul_of_nonneg_right (Tower.cut_bound x)
    (XY.Square.Near.positive t K μ).le]

theorem sample_field (f : J → Site L) (t K μ : ℝ) (hh : |h| ≤ 1) (d : Bool) :
    Pack (Site L) 2 (8*magnitude t K μ) (adOp (Cloud.sample f d) (fieldOp t K μ h L)) := by
  rw [Cloud.sample,smul_ad,collective,sum_ad]
  exact Pack.mean (fun i => ladder_field t K μ hh (f i) d)

theorem defect_ad (a : ℝ) (A B T : Op X) :
    adOp (Cloud.defect a A B) T = -(adOp Aᴴ T * B + Aᴴ * adOp B T) := by
  rw [Cloud.defect,sub_ad,smul_ad,show adOp 1 T = 0 by simp [adOp],smul_zero,zero_sub,product_ad]

theorem defect_field (f : J → Site L) (g : Y → Site L) (t K μ a : ℝ) (hh : |h| ≤ 1) :
    Pack (Site L) 3 (16*magnitude t K μ)
      (adOp (Cloud.defect a (Cloud.sample f false) (Cloud.sample g false)) (fieldOp t K μ h L)) := by
  rw [defect_ad,sample_adj]
  refine (((sample_field f t K μ hh true).mul (sample_pack g false)).add
    ((sample_pack f true).mul (sample_field g t K μ hh false))).neg.bound ?_
  linarith

theorem defect_local {f : J → X} {g : Y → X} (hf : Function.Injective f)
    (hg : Function.Injective g) (h₁ : 4/pop J ≤ δ) (h₂ : 4/pop Y ≤ δ)
    (a : ℝ) (ht : Pack X n b T) :
    Pack X (n+1) (n*δ*b)
      (adOp (Cloud.defect a (Cloud.sample f false) (Cloud.sample g false)) T) := by
  rw [defect_ad,sample_adj]
  refine (((ht.average hf true).mul (sample_pack g false)).add
    (((sample_pack f true).mul (ht.average hg false)).mono (by omega))).neg.bound ?_
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht.nn)
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

end XY.Square.Strand
