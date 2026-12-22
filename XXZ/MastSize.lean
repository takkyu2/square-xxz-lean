module

public import XXZ.MastMean

/-!
# Price per witness logarithmic in the outer width
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

theorem names_bound (M : Board L N) (A : Finset M.r.Blocks) (u : Story L N) :
    ((names M A u).card:ℝ) ≤ 27*((uniform fun b => listSum M A b u)+A.card)*M.R^2 := by
  have he : (names M A u).card ≤ ∑ b : Dawn.Box, ∑ i : A,
      (Sun.count M.r (i.val+Dawn.delta M.r b) u + 1)*M.R^2 := by
    refine card_biUnion_le.trans (sum_le_sum fun b _ =>
      card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans ?_))
    exact (Sun.probes_size M.scale _ _).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Sun.count_turns ..)))
  have hc : (Fintype.card Dawn.Box:ℝ) = 27 := by norm_num [Dawn.Box,Dir]
  refine (Nat.cast_le.mpr he).trans_eq ?_
  push_cast
  simp only [← Finset.sum_mul,Finset.sum_add_distrib,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_one,Facet.uniform,listSum,hc]
  ring

def price (R : ℕ) := Real.log (27*(R:ℝ)^5)

theorem names_fee (hr : 1 ≤ (M.R:ℝ)) (A : Finset M.r.Blocks) (u : Story L N) :
    Real.exp (-price M.R)*(names M A u).card ≤
      (uniform fun b => listSum M A b u)/M.R^3 + A.card := by
  have he : 0 < (M.R:ℝ) := by linarith
  rw [Real.exp_neg,price,Real.exp_log (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine (names_bound M A u).trans ?_
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n:=3))
    (Nat.cast_nonneg (α:=ℝ) A.card)
  field_simp
  nlinarith only [hh]

end XY.Square.Mast
