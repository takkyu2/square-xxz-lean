module

public import XXZ.ColorSecant

/-!
# Integer transition matrix from powers to homogeneous Bernstein coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

namespace Curves

variable {F : Line} {i j z : ℤ} {h : ℕ}

def bank : ℤ := 10^15

def transform (i j : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1000000000000000
  | 0, 1 => 1000000000000*i
  | 0, 2 => 1000000000*i^2
  | 0, 3 => 1000000*i^3
  | 0, 4 => 1000*i^4
  | 0, 5 => i^5
  | 1, 0 => 5000000000000000
  | 1, 1 => 4000000000000*i + 1000000000000*j
  | 1, 2 => 3000000000*i^2 + 2000000000*i*j
  | 1, 3 => 2000000*i^3 + 3000000*i^2*j
  | 1, 4 => 1000*i^4 + 4000*i^3*j
  | 1, 5 => 5*i^4*j
  | 2, 0 => 10000000000000000
  | 2, 1 => 6000000000000*i + 4000000000000*j
  | 2, 2 => 3000000000*i^2 + 6000000000*i*j + 1000000000*j^2
  | 2, 3 => 1000000*i^3 + 6000000*i^2*j + 3000000*i*j^2
  | 2, 4 => 4000*i^3*j + 6000*i^2*j^2
  | 2, 5 => 10*i^3*j^2
  | 3, 0 => 10000000000000000
  | 3, 1 => 4000000000000*i + 6000000000000*j
  | 3, 2 => 1000000000*i^2 + 6000000000*i*j + 3000000000*j^2
  | 3, 3 => 3000000*i^2*j + 6000000*i*j^2 + 1000000*j^3
  | 3, 4 => 6000*i^2*j^2 + 4000*i*j^3
  | 3, 5 => 10*i^2*j^3
  | 4, 0 => 5000000000000000
  | 4, 1 => 1000000000000*i + 4000000000000*j
  | 4, 2 => 2000000000*i*j + 3000000000*j^2
  | 4, 3 => 3000000*i*j^2 + 2000000*j^3
  | 4, 4 => 4000*i*j^3 + 1000*j^4
  | 4, 5 => 5*i*j^4
  | 5, 0 => 1000000000000000
  | 5, 1 => 1000000000000*j
  | 5, 2 => 1000000000*j^2
  | 5, 3 => 1000000*j^3
  | 5, 4 => 1000*j^4
  | 5, 5 => j^5
  | _, _ => 0

def monomial (n : ℕ) (x y : ℝ) (k : ℕ) := x^(n-k) * y^k

def evaluate (n : ℕ) (x y : ℝ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), monomial n x y k * f k

set_option maxHeartbeats 2400000 in
theorem conversion (i j : ℤ) (x y : ℝ) (hh : h < 6) :
    evaluate 5 x y (fun k => (transform i j k h:ℝ)) =
      (bank:ℝ)*(x+y)^(5-h) * (x*unit i+y*unit j)^h := by
  interval_cases h <;>
    norm_num [evaluate,monomial,sum_range_succ,transform,bank,unit] <;> ring

theorem power (i j : ℤ) (he : x+y=1) (hh : h < 6) :
    evaluate 5 x y (fun k => (transform i j k h:ℝ)) =
      (bank:ℝ) * (x*unit i+y*unit j)^h := by rw [conversion _ _ _ _ hh,he,one_pow,mul_one]

def affine (u v : ℤ) (k : ℕ) :=
  transform 0 1000 k 0 * u + transform 0 1000 k 1 * (v-u)

theorem shifted (u v : ℤ) (he : x+y=1) :
    evaluate 5 x y (fun k => (affine u v k:ℝ)) = bank*(x*(u:ℝ)+y*(v:ℝ)) := by
  have h : evaluate 5 x y (fun k => (affine u v k:ℝ)) =
      evaluate 5 x y (fun k => (transform 0 1000 k 0:ℝ)) * u +
      evaluate 5 x y (fun k => (transform 0 1000 k 1:ℝ)) * ((v:ℝ)-u) := by
    unfold evaluate
    rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold affine
    push_cast
    ring
  rw [h,power _ _ he (by decide),power _ _ he (by decide),show x=1-y by linarith only [he]]
  norm_num [unit]
  ring

end Curves

end XY.Square.Dots.Prism
