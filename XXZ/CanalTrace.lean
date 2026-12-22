module

public import XXZ.CanalExpand

/-!
# Normalizing the expanded positive sum by the unperturbed trace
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

variable (D : Fin N → Gate L)

def outlay (δ : ℝ) (b : Fin N → ℝ) :=
  ∑ i : Fin N, (δ*b i + 2*(D i).slots.card)

def GoodNorm (t K δ : ℝ) (b : Fin N → ℝ) :=
  ∀ i, ‖operator (D i).toFrame t K δ‖ ≤ Real.exp (δ*(Frost.top t K L + b i))

theorem trace (hd : 0 < δ) (b : Fin N → ℝ) (hg : GoodNorm D t K δ b) :
    ∑ u : Story L N, ∑ w : Film L N, ∑ v : Film L N,
      filmValue D t K δ u w v ≤
        Crown.moment t K 0 (N*δ) L * Real.exp (volume L + outlay D δ b) := by
  have he := Frost.ring_bound (fun i => span (D i) t K δ)
    (fun i => ticket (D i) (δ * (Frost.top t K L + b i)))
    (fun i => span_norm _ (hg i))
  rw [expand,Complex.norm_real,Real.norm_eq_abs] at he
  refine ((le_abs_self _).trans he).trans ?_
  simp only [ticket,mul_add,add_assoc,Finset.sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,outlay]
  rw [← mul_assoc]
  exact Frost.estimate t K L (mul_pos (by exact_mod_cast NeZero.pos N) hd)

end XY.Square.Canal
