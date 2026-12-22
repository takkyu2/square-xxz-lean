module

public import XXZ.SleetWalk

/-!
# A single signed comparison of two origins via three translations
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

def Drift (w : Film L N → ℝ) (Z c : ℝ) (ho : 2 ∣ L+3) (a : ℝ) (q : Mark L N) :=
  ∀ d, Cost w Z c (fun v => a * signed d (diff ho q v))

theorem Drift.rate {w : Film L N → ℝ} (hw : ∀ v, 0 ≤ w v) {q r s : Mark L N}
    (h₁ : Drift w Z c ho (3*a) q) (h₂ : Drift w Z c ho (3*a) r)
    (h₃ : Drift w Z c ho (3*a) s) :
    Drift w Z c ho a (q+r+s) := by
  intro d
  let F (i : Fin 3) (v : Film L N) := 3*a * ![signed d (diff ho q v),
      signed (fun z => d (z-q)) (diff ho r v),signed (fun z => d (z-(q+r))) (diff ho s v)] i
  have hc (i) : Cost w Z c (F i) := by
    fin_cases i
    · exact h₁ d
    · exact h₂ _
    · exact h₃ _
  apply (blend hw hc).le hw
  intro v
  apply le_of_eq
  unfold F
  rw [uniform]
  norm_num [Fin.sum_univ_succ]
  simp_rw [transport,signed,← uniform_scale,← uniform_add]
  rw [uniform,uniform]
  rw [div_right_comm]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  simp only [diff,add_assoc]
  ring

end XY.Square.Sleet
