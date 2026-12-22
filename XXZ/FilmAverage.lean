module

public import XXZ.FilmMarch

/-!
# Two-column traces in the long strip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Strip

open Finset Matrix
open scoped MatrixOrder Kronecker

variable {d f k : Type} [Fintype d] [DecidableEq d] [Fintype f] [Fintype k]
  {T : Bool → k → f → Mat d} {ρ : Bool → Mat d} {a s : ℝ} {q : k} {L n : ℕ}


def terms (g : Bool → ℝ) (n : ℕ) := ∑ i : Fin n, g (shift false i)

theorem terms_formula (g : Bool → ℝ) (n : ℕ) :
    terms g n = n*((g false + g true)/2) +
      (if n%2=0 then 0 else (g false - g true)/2) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,Fin.sum_univ_castSucc]
    change terms g n + g (shift false n) = _
    rw [ih,shift,Nat.cast_succ]
    split_ifs <;> try omega
    all_goals (simp; ring)

theorem mean (g : Bool → ℝ) (n : ℕ) :
    Tendsto (fun L : ℕ => terms g (L+1-n) / L) atTop (𝓝 ((g false + g true)/2)) := by
  let c := (g false+g true)/2
  let e := (g false-g true)/2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun L : ℕ => (|((1:ℝ)-n)*c| + |e|)/L) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop n] with L hL
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [Real.norm_eq_abs,terms_formula,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  change |((L+1-(n:ℝ))*c+(if _ then _ else e))/L-c| ≤ _
  rw [div_sub' hl.ne',abs_div,abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  rw [show ∀ b : ℝ, (L+1-(n:ℝ))*c+b-L*c = (1-n)*c+b from fun b => by ring]
  exact (abs_add_le ..).trans (add_le_add le_rfl (by split <;> simp [abs_nonneg]))

def issue [DecidableEq f] (L : ℕ) (A : Bool → Mat (Fin n → f)) : Mat (Fin L → f) :=
  ∑ i : Bath.Starts L n, Bath.lift i (A (shift false i.val))

theorem March.mean [DecidableEq f] (h : March T ρ q a) (A : Bool → Mat (Fin n → f)) :
    Tendsto (fun L : ℕ => (block T ρ false L * issue L A).trace / L) atTop
      (𝓝 (((block T ρ false n * A false).trace + (block T ρ true n * A true).trace)/2)) := by
  simp only [issue,Finset.mul_sum,Matrix.trace_sum,h.local_trace]
  exact Strip.mean (fun b => (block T ρ b n * A b).trace) n

end SquareBand.Strip
