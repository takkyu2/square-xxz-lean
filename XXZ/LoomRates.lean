module

public import XXZ.LoomPairs

/-!
# Prices, orientations and fixed-point scalings of a vertical bid
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

open Contraction
open SquareBand.Gram


structure Bid (n : ℕ) where
  a : ℕ
  b : ℕ
  t : ℕ
  u : ℕ
  d : ℕ
  r : ℕ
  P : Words
  Q : Words
  J : Words
  H : Words

namespace Bid

variable (s : Bid n)

def Fits := 0 < n ∧ n ≤ 1500 ∧ s.d ≤ n ∧ 0 < s.a ∧ 0 < s.b ∧
  s.a ≤ 5000 ∧ s.b ≤ 5000 ∧ 2^26 ≤ 4*s.a*s.b ∧
  0 < s.t ∧ 0 < s.u ∧ s.t ≤ 131072 ∧ s.u ≤ 131072 ∧
  s.t ≤ 2*s.u ∧ s.u ≤ 2*s.t

instance : Decidable s.Fits := by unfold Fits; infer_instance

def sigma : ℝ := s.a / (s.b : ℝ)
def rate : ℝ := s.r / (10:ℝ)^10
def tau : ℝ := s.t / (s.u : ℝ)
def normJ : ℕ := 2*s.a*s.b
def gamma : ℕ := 2*s.a^2*s.b^2*s.t*s.u
def Jn (i j : ℕ) := entry 27 (s.J j) i
def matrix : RM n := Matrix.of fun i j => (s.Jn i j:ℝ) / s.normJ
def part (i : ℕ) : ℤ := if i < s.d then (s.t:ℤ)^2 else (s.u:ℤ)^2

def Outside (i j : ℕ) : ℤ :=
  (if s.P i = j then 2*(s.a:ℤ)^2 else 0) - (if s.Q i = j then 2*(s.b:ℤ)^2 else 0)

def Opposite := ∀ i j : Fin n, s.Jn i j + s.Jn j i = s.Outside i j

theorem rate_nonneg : 0 ≤ s.rate := by unfold rate; positivity

variable {s} (h : s.Fits)
include h

theorem Fits.positive : 0 < (s.a:ℝ) ∧ 0 < (s.b:ℝ) ∧ 0 < (s.t:ℝ) ∧ 0 < (s.u:ℝ) := by
  unfold Fits at h
  exact_mod_cast (show 0 < s.a ∧ 0 < s.b ∧ 0 < s.t ∧ 0 < s.u by omega)

theorem Fits.prices : 0 < s.sigma ∧ 0 < s.tau ∧ 0 < (s.gamma:ℝ) := by
  obtain ⟨ha,hb,ht,hu⟩ := h.positive
  simp only [sigma,tau,gamma,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem Fits.size : n ≤ 2^11 := by unfold Fits at h; omega

theorem Fits.matrix_le (i j : Fin n) : |s.matrix i j| ≤ 2 := by
  have hz : (offset 27:ℤ) ≤ 2*(s.normJ:ℤ) := by
    have hy : 2^26 ≤ 4*s.a*s.b := by unfold Fits at h; omega
    norm_num [offset,normJ]
    exact_mod_cast hy.trans (by ring_nf; exact le_rfl : 4*s.a*s.b ≤ 2*(2*s.a*s.b))
  have hj : |s.Jn i j| ≤ 2*(s.normJ:ℤ) :=
    (scalar_bound (by decide : 0 < 27) _ _).trans hz
  have hn : 0 < (s.normJ:ℝ) := by exact_mod_cast (show 0 < s.normJ by norm_num [offset] at hz; omega)
  rw [matrix,Matrix.of_apply,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  exact_mod_cast hj

end Bid

end Board

end XY.Square.Weld.Loom
