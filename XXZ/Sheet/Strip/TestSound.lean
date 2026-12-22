module

public import XXZ.Sheet.Strip.RowTest

/-! Soundness of the two independently rounded integer row tests. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Test

open Matrix Finset Lanes

variable {r b w n S R E H : ℕ} {p q u : List ℕ} {t : Bundle}

theorem gram_row (hc : Consistent r w b p t) (hn : t.slices.length = n)
    (hs : 0 < S) (he : 0 < E) (hg : defect r b S E t.input = true) (i : Fin r) :
    ∑ j, |(gram (column r w n S t.slices) - 1) i j| ≤ 1 / (E:ℝ) := by
  let v := residual b S t.input (fun _ => 1) i
  have h : count r v * E ≤ S^2 := of_decide_eq_true (each_iff.mp hg i)
  have h' : (count r v:ℝ) / (S:ℝ)^2 ≤ 1 / E := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h
  rw [column_gram hn]
  rw [cast_count, Finset.sum_div] at h'
  refine le_trans (sum_le_sum ?_) h'
  intro j _
  rw [error_gram _ hs, abs_div, abs_of_pos (by positivity : 0 < (S:ℝ)^2)]
  unfold v
  rw [residual_eq _ hc.gram]

def lowerRoot (r R : ℕ) (u : List ℕ) (i : Fin r) := (coord u i:ℝ) / R

theorem root_pos (hR : 0 < R) (hu : roots r q u = true) (i : Fin r) :
    0 < lowerRoot r R u i := by
  have ht := (roots_eq hu i).1
  unfold lowerRoot
  positivity

theorem root_square (R : ℕ) (hu : roots r q u = true) (i : Fin r) :
    lowerRoot r R u i ^ 2 ≤ prob r (↑(R^2:ℕ)) q i := by
  rw [lowerRoot, div_pow, prob, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (roots_eq hu i).2) (by positivity)

theorem push_row (hc : Consistent r w b p t) (hn : t.slices.length = n)
    (hs : 0 < S) (hR : 0 < R) (hh : 0 < H)
    (hu : roots r q u = true) (hf : drift r b S H t.output q u = true) (i : Fin r) :
    ∑ j, |(push (column r w n S t.slices) (diagonal (prob r (↑(R^2:ℕ)) p)) -
      diagonal (prob r (↑(R^2:ℕ)) q)) i j| / (lowerRoot r R u i * lowerRoot r R u j)
      ≤ 1 / (H:ℝ) := by
  let v := residual b S t.output (coord q) i
  let z (j : ℕ) := up (v j) (coord u j)
  have hi := (roots_eq hu i).1
  have h : count r z * H ≤ coord u i * S^2 := of_decide_eq_true (each_iff.mp hf i)
  have h' : (count r z:ℝ) / ((coord u i:ℝ) * (S:ℝ)^2) ≤ 1 / H := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h
  rw [column_push hn]
  rw [cast_count, Finset.sum_div] at h'
  refine le_trans (sum_le_sum ?_) h'
  intro j _
  have hj := (roots_eq hu j).1
  have ht := up_le hj (v j)
  change _ ≤ (z j:ℝ) / _
  refine le_trans ?_ (div_le_div_of_nonneg_right ht (by positivity))
  unfold v coord
  rw [error_push _ hs (pow_pos hR 2), abs_div, abs_of_pos (by positivity : 0 < (S:ℝ)^2 * ↑(R^2:ℕ)),
    residual_eq _ hc.push, Nat.cast_pow, lowerRoot, lowerRoot]
  unfold coord at *
  apply le_of_eq
  field_simp

theorem valid (hc : Consistent r w b p t) (hn : t.slices.length = n)
    (hs : 0 < S) (hR : 0 < R) (he : 0 < E) (hh : 0 < H)
    (hp : level r (R^2) p = true) (hq : level r (R^2) q = true)
    (hu : roots r q u = true) (hg : defect r b S E t.input = true)
    (hf : drift r b S H t.output q u = true)
    {s : ℝ} (hs₁ : s^2 * (1 + 1 / (E:ℝ)) ≤ 1) (hs₂ : s^2 * (1 + 1 / (H:ℝ)) ≤ 1) :
    Check (column r w n S t.slices) (diagonal (prob r (↑(R^2:ℕ)) p))
      (prob r (↑(R^2:ℕ)) q) (lowerRoot r R u) (1 / E) (1 / H) s := by
  refine ⟨level_pos _ _ _,?_,level_unit (pow_pos hR _) hq,root_pos hR hu,root_square R hu,
    gram_row hc hn hs he hg,push_row hc hn hs hR hh hu hf,by positivity,hs₁,hs₂,?_⟩
  · simpa using level_unit (pow_pos hR _) hp
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast he

end Strip.Test

end SquareBand
