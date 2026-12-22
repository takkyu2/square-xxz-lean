module

public import XXZ.FilmBounds

/-!
# Recovering physical gains from the distinguished sequence of outcomes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Mat d} {ρ : Bool → Mat d}
  {q : U} {V : Bool → Col w → Mat d}


def amp : ℝ := 9999999999/10000000000
def kept : ℝ := amp^2*(1-1/10^12)

structure Ready (T : Bool → U → Col w → Mat d) (ρ : Bool → Mat d) (q : U)
    (V : Bool → Col w → Mat d) : Prop extends Strip.March T ρ q kept where
  marked : ∀ b x, T b q x = amp • V b x

def score (T : Bool → U → Col w → Mat d) (ρ : Bool → Mat d) (b : Bool)
    (A : Mat (Board w n)) := (Strip.block T ρ b n * A).trace

def raw (V : Bool → Col w → Mat d) (ρ : Bool → Mat d) (b : Bool)
    (A : Mat (Board w n)) := (Strip.density (Strip.scheme V b n) (ρ b) * A).trace

def debit (n : ℕ) (c g : ℝ) := (amp^n)^2*g - c*(1-kept^n)

omit [NeZero w] in
theorem Ready.physical (h : Ready T ρ q V) (b : Bool) {A : Mat (Board w n)}
    (hu : Rayleigh A (-1)) {g : ℝ} (hg : g ≤ raw V ρ b A) :
    debit n 1 g ≤ score T ρ b A := by
  have hb := h.toMarch.trial h.marked b (A := -A) (by norm_num : (0:ℝ) ≤ 1)
    (by rwa [neg_neg])
  simp only [Matrix.mul_neg,trace_neg] at hb
  have hv := mul_le_mul_of_nonneg_left hg (sq_nonneg (amp^n))
  unfold raw at hv
  unfold debit score
  linarith only [hb,hv]

theorem Ready.rim (h : Ready T ρ q V) (d b : Bool) (z : Fin n) (a : Axis)
    {D A E : Mat (Row n)} (ht : TestedAt D A E)
    {g : ℝ} (hg : g ≤ -raw V ρ d (actual w z b a E A)) :
    debit n 68 g - tol ≤ -score T ρ d (actual w z b a D A) := by
  have h₀ := (actual_change ht w z b a).upper.density (h.toMarch.positive d n)
  rw [h.toMarch.normal,mul_one,Matrix.trace_mul_comm,Matrix.mul_neg,Matrix.mul_sub,trace_neg,trace_sub] at h₀
  have h₁ := h.toMarch.trial h.marked d (by norm_num : (0:ℝ) ≤ 68)
    (actual_upper ht w z b a)
  have hv := mul_le_mul_of_nonneg_left hg (sq_nonneg (amp^n))
  unfold raw at hv
  unfold debit score
  linarith only [h₀,h₁,hv]

omit [NeZero w] in
theorem Ready.spin (h : Ready T ρ q V) (b : Bool) (p l : Fin n) (i j : Fin w) (a : Axis)
    {g : ℝ} (hg : g ≤ raw V ρ b (dot p i a * dot l j a)) :
    debit n 1 g ≤ score T ρ b (dot p i a * dot l j a) :=
  h.physical b (by simpa using ((dot_bound p i a).mul (dot_bound l j a)).lower) hg

end SquareBand.Film
