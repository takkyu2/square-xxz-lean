module

public import XXZ.CanalFrame

/-!
# Hermitian energy cost of local cuts and independent edge slopes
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

variable (d : Frame L) {ψ : Wave (Site L)}

theorem extra_bound (m : Record L) (hv : XY.mass ψ = 1) :
    (ev ψ (extra d m)).re ≤ if m ∈ d.cut then 16 else 0 := by
  by_cases h : m ∈ d.cut
  · have hx := ends_value m.1 hv
    simp [extra,h,ev_smul]
    linarith
  simp [extra,h]

theorem excess_bound (ht : 0 < t) (hk : 2*t < K) (hv : XY.mass ψ = 1) :
    (ev ψ (excess d t K)).re ≤ toll d t K := by
  simp only [excess,ev_sum,ev_smul,Complex.re_sum,
    Complex.re_ofReal_mul]
  have hh := sum_le_sum (s:=univ) fun m _ =>
    mul_le_mul_of_nonneg_left (extra_bound d m hv) (Crown.rate_pos ht hk m).le
  simp only [mul_ite,mul_zero,← sum_filter,show univ.filter (fun m => m ∈ d.cut) = d.cut by ext;simp,
    ← Finset.sum_mul] at hh
  exact hh.trans (le_of_eq (mul_comm ..))

theorem premium (b : Edge L → ℝ)
    (hf : ∀ e σ, e ∉ walls σ → |d.f e σ - d.f e (switch e σ)| ≤ b e)
    (hb : ∀ e, b e ≤ 1) (m : Record L) (hv : XY.mass ψ = 1) :
    (ev ψ (skew d m)).re ≤ (ev ψ (stamp m)).re + (b m.1)^2 := by
  rcases m with ⟨e,_|_⟩
  · simp [skew,stamp,direct,conjugate_diag,sq_nonneg]
  have he := rotate_cap e (hf e) (hb e) hv
  have hi : conjugate (d.f e) (direct e + Walls.rotate e) =
      direct e + conjugate (d.f e) (Walls.rotate e) := by
    have hd : conjugate (d.f e) (direct e) = direct e := conjugate_diag _ _
    rw [show conjugate (d.f e) (direct e+Walls.rotate e) = conjugate (d.f e) (direct e)+conjugate (d.f e) (Walls.rotate e) from ?_,hd]
    simp [conjugate,direct,mul_add,add_mul]
  simp only [skew,stamp,ite_true,hi,ev_add,Complex.add_re]
  linarith

end XY.Square.Canal
