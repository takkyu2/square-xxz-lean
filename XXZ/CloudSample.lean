module

public import XXZ.CloudStrong

/-!
# Arbitrary uniform samples and their double commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cloud

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}

def pop (J : Type) [Fintype J] : ℝ := Fintype.card J

theorem pop_pos (J : Type) [Fintype J] [Nonempty J] : 0 < pop J := by
  unfold pop
  exact_mod_cast Fintype.card_pos

def sample (f : J → X) (b : Bool) := (↑(pop J)⁻¹:ℂ) • collective f b

omit [Nonempty J] in
theorem sample_adj (f : J → X) (d : Bool) : (sample f d)ᴴ = sample f (!d) := by
  simp only [sample,collective,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_sum,ladder_adj]

omit [Nonempty J] in
theorem sum_bound (F : J → Op X) (h : ∀ x, ‖F x‖ ≤ C) : ‖∑ x, F x‖ ≤ pop J * C := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun x _ => h x).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem norm_scale (J : Type) [Fintype J] [Nonempty J] (A : Op X) :
    ‖(↑(pop J)⁻¹:ℂ) • A‖ = ‖A‖/pop J := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pop_pos _)),
    inv_mul_eq_div]

theorem sample_le (f : J → X) (d : Bool) : ‖sample f d‖ ≤ 1 := by
  rw [sample,norm_scale,div_le_iff₀ (pop_pos _),mul_comm]
  exact sum_bound _ (fun _ => ladder_op_norm ..)

theorem sample_first (f : J → Site L) (t K μ : ℝ) (hh : |h| ≤ 1) (d : Bool) :
    ‖adOp (sample f d) (fieldOp t K μ h L)‖ ≤ 8*magnitude t K μ := by
  rw [sample,smul_ad,norm_scale,div_le_iff₀ (pop_pos _),mul_comm,collective,sum_ad]
  exact sum_bound _ (fun _ => Tower.edge_first _ _ _ hh _ _)

theorem sample_comm (hf : Function.Injective f₁) (g : Y → Site L) (d e : Bool) :
    ‖adOp (sample f₁ d) (sample g e)‖ ≤ 2 / pop J := by
  rw [sample,sample,smul_ad,ad_smul,norm_scale,norm_scale,div_le_div_iff_of_pos_right (pop_pos _),
    div_le_iff₀ (pop_pos _),mul_comm]
  unfold collective
  rw [ad_sum]
  exact sum_bound _ (fun _ => ad_collective hf d _ e)

theorem sample_second (hf : Function.Injective f₁) (g : Y → Site L) (t K μ : ℝ)
    (hh : |h| ≤ 1) (d e : Bool) :
    ‖adOp (sample f₁ d) (adOp (sample g e) (fieldOp t K μ h L))‖ ≤
      32*magnitude t K μ / pop J := by
  rw [sample,sample,smul_ad,smul_ad,ad_smul,norm_scale,norm_scale,
    div_le_div_iff_of_pos_right (pop_pos _),div_le_iff₀ (pop_pos _),mul_comm]
  unfold collective
  rw [sum_ad _ _ (fieldOp t K μ h L),ad_sum]
  exact sum_bound _ (fun _ => Tower.edge_second _ _ _ hh _ _ _ hf)

theorem sample_mean (v : Wave X) (f : J → X) (y : X)
    (h : ∀ j, ‖ev v (ladder (f j) false) - ev v (ladder y false)‖ ≤ b) :
    ‖ev v (sample f false) - ev v (ladder y false)‖ ≤ b := by
  let t := ev v (ladder y false)
  let g := fun j => ev v (ladder (f j) false)
  have he : ev v (sample f false) - t = (↑(pop J)⁻¹:ℂ) * ∑ j, (g j-t) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sample,ev_smul,collective,ev_sum]
    change ((↑(pop J)⁻¹:ℂ) * ∑ j, g j) - t = _
    simp only [pop,Complex.ofReal_natCast,Complex.ofReal_inv]
    have hn : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=J)).ne'
    field_simp
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pop_pos _)),
    inv_mul_le_iff₀ (pop_pos _)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun i _ => h i).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul]; rfl))

end XY.Square.Cloud
