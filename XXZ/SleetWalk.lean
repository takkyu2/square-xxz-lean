module

public import XXZ.SleetTick

/-!
# Distributing a signed translation along a straight path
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

theorem transport (q : Mark L N) (d : Mark L N → Bool) (f : Mark L N → ℝ) :
    signed (fun z => d (z-q)) f = signed d (fun z => f (z+q)) := by
  unfold signed
  rw [← uniform_comp (fun z => Facet.val (d (z-q))*f z) (Equiv.addRight q)]
  simp [Function.comp_def]

theorem slide (ho : 2 ∣ L+3) (v : Film L N) (q z : Mark L N) (k : ℕ) :
    ∑ i : Fin k, diff ho q v (z + i.val • q) = diff ho (k • q) v z := by
  rw [Fin.sum_univ_eq_sum_range (fun i => diff ho q v (z+i • q))]
  simp only [diff]
  let f (i : ℕ) := mark ho v (z+i • q)
  have he (i : ℕ) : z+i • q + q = z+(i+1) • q := by rw [succ_nsmul,add_assoc]
  simp_rw [he]
  simpa only [f,zero_smul,add_zero] using sum_range_sub' f k

theorem move (ho : 2 ∣ L+3) (v : Film L N) (q : Mark L N) (k : ℕ) [NeZero k]
    (d : Mark L N → Bool) (a : ℝ) :
    uniform (fun i : Fin k => a*k*signed (fun z => d (z-i.val • q)) (diff ho q v)) =
      a*signed d (diff ho (k • q) v) := by
  simp_rw [transport,signed,← uniform_scale]
  rw [uniform_outer]
  apply congrArg uniform
  funext z
  rw [uniform,← Finset.mul_sum,← Finset.mul_sum,slide,Fintype.card_fin]
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  field_simp

theorem trail {w : Film L N → ℝ} (hw : ∀ v, 0 ≤ w v)
    {q : Mark L N} {k : ℕ}
    (h : ∀ d, Cost w Z c (fun v => a*k*signed d (diff ho q v))) (d : Mark L N → Bool) :
    Cost w Z c (fun v => a*signed d (diff ho (k • q) v)) := by
  by_cases hk : k = 0
  · simpa [hk,diff,signed,uniform] using h d
  have : NeZero k := ⟨hk⟩
  have hm := blend hw (fun i : Fin k => h (fun z => d (z-i.val • q)))
  simpa only [move] using hm

end XY.Square.Sleet
