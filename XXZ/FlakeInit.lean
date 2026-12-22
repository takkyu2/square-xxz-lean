module

public import XXZ.FlakeTails

/-!
# Choice of the comparison constants at a reference coupling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {γ ε H : ℝ} {n : ℕ}

variable {κ m e b δ : ℝ}

structure Inputs (t κ m e C γ ε : ℝ) : Prop where
  base : Cusp.Base t κ m
  factor : Factor C γ ε
  sp : 4/κ ≤ C
  tm : 128*t ≤ C
  tol : 28*ε ≤ e^2
  pos : 0 < e

theorem inputs (p : Cusp.Base t κ m) (he : 0 < e) :
    ∃ C γ ε, Inputs t κ m e C γ ε := by
  let C := max (4/κ) (128*t)
  have ht := p.pos
  have hc : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let γ := min (1/48) (1/(36*C))
  let ε := min 1 (e^2/28)
  refine ⟨C,γ,ε,p,⟨?_,by unfold γ; positivity,min_le_left ..,min_le_left ..,
    by unfold ε; positivity⟩,le_max_left ..,le_max_right ..,?_,he⟩
  · rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right ..
  rw [mul_comm,← le_div_iff₀ (by norm_num)]
  exact min_le_right ..

theorem Inputs.phase (p : Inputs t κ m e C γ ε) (hk : Cusp.Band t κ δ K)
    (hb : 0 < β) (hl : 1 ≤ β*H) : Phase t K β C γ ε H := by
  have ht := p.base.pos
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) p.base.side
  exact ⟨ht,hk.1,hb,p.factor,hl,le_trans
    (div_le_div_of_nonneg_left (by norm_num) hκ hk.2.1) p.sp,p.tm⟩

end XY.Square.Sleet
