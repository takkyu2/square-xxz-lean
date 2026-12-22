module

public import XXZ.CanalLower

/-!
# The charge readout on two successive color fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (d : Gate L) (ho : 2 ∣ L+3)

def work (δ : ℝ) (l : Letter L) (σ ρ : Config (Site L)) :=
  δ*d.V (dye ho σ) + amount d l (dye ho σ) (dye ho ρ)

def data (l : Letter L) := bits d l + d.slots.card

theorem value_lower (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    {l : Letter L} {σ ρ τ : Config (Site L)} (ha : fits d l σ ρ τ) :
    Crown.mass t K δ l * Real.exp (work d ho δ l σ ρ) * (2:ℝ)^data d l ≤
      value d t K δ l (dye ho σ) (dye ho ρ) (dye ho τ) := by
  rw [value,ite_eq_left ((image_match d ho _ _).mpr ha.1),work,data,pow_add,Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (local_lower d ho ht hk hd ha) (Real.exp_pos _).le)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) d.slots.card))
  ring

variable (D : Fin N → Gate L)

def Accepts (u : Story L N) (v w : Film L N) :=
  ∀ i, fits (D i) (u i) (v i) (w i) (v (i+1))

def budget (u : Story L N) := ∑ i, data (D i) (u i)

def profit (δ : ℝ) (u : Story L N) (v w : Film L N) :=
  ∑ i, work (D i) ho δ (u i) (v i) (w i)

theorem lower (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    {v w : Film L N} (ha : Accepts D u v w) :
    Crown.price t K δ u * Real.exp (profit ho D δ u v w) * (2:ℝ)^budget D u ≤
      filmValue D t K δ u (paint ho w) (paint ho v) := by
  rw [Crown.price,profit,budget,Real.exp_sum,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,filmValue]
  refine prod_le_prod₀ ?_ fun i _ => value_lower _ ho ht hk hd (ha i)
  intro i _
  have h : 0 < Crown.mass t K δ (u i) := by
    cases u i with
    | none => exact one_pos
    | some m => exact mul_pos hd (rate_pos ht hk m)
  positivity

end XY.Square.Canal
