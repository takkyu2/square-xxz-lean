module

public import XXZ.QuayPrepare

/-!
# Uniform cost and minimum fraction at the intermediate scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ}

theorem finish (hh : High M.e M.k l) (hs : band M l)
    (t : Tower j p M.p) (hp : Sleet.Fits p M.n (2^l))
    (he : 0 ≤ M.e) (hj : j ≤ 3*l) (hk : M.k = j+l) :
    ∃ P, holds M p P (M.m-17*M.e) ∧
      Priced M.weight M.norm (tiny M.k) (credit M.e/2*(M.d*((2^l:ℕ):ℝ)^3)) P := by
  have hx : M.B = 2^j*2^l := by rw [M.scene.size,hk,pow_add]
  obtain ⟨P,ha,hc⟩ := climb hh hs t rfl hp le_rfl hj hx
  refine ⟨P,?_,Priced.lower hc M.hw ?_⟩
  · intro u z hn ht
    refine le_trans ?_ (ha u z hn ht)
    exact le_add_of_nonneg_right (by unfold tol; positivity)
  have hd := M.scene.hd
  exact mul_le_mul_of_nonneg_right (Dawn.slope_lower (by unfold credit; positivity)
    (one_le_pow₀ (by norm_num))) (by positivity)

end XY.Square.Quay
