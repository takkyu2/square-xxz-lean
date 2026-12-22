module

public import XXZ.RippleLinear
public import XXZ.RippleContinuity

/-!
# Exact moment formula after averaging over both current insertions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Matrix Expansion Rill Jet
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}

def profile (G : Finset (Site L)) (u : Cell) : ℂ := overlap G (project L u)

theorem profile_le (G : Finset (Site L)) (u : Cell) : ‖profile G u‖ ≤ 1 := by
  have hh (x : Site L) : 0 ≤ flag G x ∧ flag G x ≤ 1 := by unfold flag; split <;> norm_num
  rw [profile,Complex.norm_real,Real.norm_eq_abs,overlap,
    abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ => (hh _).1) (Nat.cast_nonneg _))]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact (sum_le_sum fun _ _ => (hh _).2).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one])

theorem profile_eq (G : Finset (Site L)) :
    profile G = (G.card:ℂ)⁻¹ • ∑ x ∈ G, viewed G x := by
  funext u
  simp only [profile,overlap,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,Complex.ofReal_natCast,
    Pi.smul_apply,smul_eq_mul,Finset.sum_apply,viewed,div_eq_inv_mul]

theorem trace_eq (hi : UniformWave ψ) (G : Finset (Site L)) (c d : Weights) (n : ℕ) :
    trace c d n (inBox L ψ) (profile G) =
      (ev ψ (adOp (region G d) ((adOp (Expansion.total c L))^[n] (region G d)))).re /
        (2*G.card) := by
  rw [trace,entry_eq hi]
  let F := entryMap c d n (inBox L ψ)
  change (F (profile G)).re / 2 = (∑ x ∈ G, F (viewed G x)).re / (2*G.card)
  rw [profile_eq,map_smul,map_sum,smul_eq_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem moments (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ)
    (G : Finset (Site L)) (hn : Odd n) :
    (Rill.lines hg G).moment n =
      trace (Expansion.field t K μ h) (Expansion.flux t false) n (inBox L ψ) (profile G) := by
  rw [Rill.moment_odd hg G hn,trace_eq hi,field_total,flow_eq]

theorem controlled (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (G : Finset (Site L)) :
    (Rill.lines hg G).Controlled (32*(Expansion.B t K μ)^2) (64*Expansion.B t K μ) := by
  intro n hn
  rw [moments hg hi G hn]
  exact entry_bound (profile_le G) (field_within t K μ hh) (flux_within t K μ false)
    (B_pos _ _ _) (inBox_bound hg.unit) n

end XY.Square.Ripple
