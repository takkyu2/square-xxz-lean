module

public import XXZ.ColorMatch

/-!
# Coefficient arrays in degree order with a 64-word stride
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Atlas hiding Terms

variable {P Q : Pages} {s : Slice} {f : ℕ → ℝ}

abbrev Sheet := ℕ → ℕ → ℤ

def series (G : Sheet) (a n : ℕ) (f : ℕ → ℝ) :=
  ∑ u ∈ range a, ∑ j ∈ range n, (G u j:ℝ)*f (idx j u)

def levels (G : Sheet) (n k : ℕ) (a : ℕ) : ℕ → Report
  | 0 => blank
  | j+1 =>
    sumR (monomial (Nat.add (Nat.mul 8 a) j) (G (Nat.add (Nat.mul 64 k) a) j))
      (levels G n k a j)

def chapter (G : Sheet) (n k : ℕ) : ℕ → Report
  | 0 => blank
  | a+1 => sumR (levels G n k a n) (chapter G n k a)

def sections (G : Sheet) (n : ℕ) : Pages := fun k => chapter G n k 64

theorem level_key {j : ℕ} (hj : j < 8) (k a) :
    unroll (512*k + (8*a+j)) = idx j (64*k+a) := by
  change idx ((512*k+(8*a+j)) &&& (2^3-1)) ((512*k+(8*a+j)) >>> 3) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  norm_num
  congr 1 <;> omega

theorem levels_ok (G n k a j f) (hj : j ≤ 8) :
    Means (each (f ∘ unroll) k) (levels G n k a j)
      (∑ t ∈ range j, (G (64*k+a) t:ℝ)*f (idx t (64*k+a))) := by
  induction j with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ j ih =>
    have hv := means_mono (q:=each (f ∘ unroll) k) (8*a+j) (G (64*k+a) j)
    rw [each,Function.comp_apply,level_key hj] at hv
    rw [sum_range_succ,add_comm (∑ t ∈ range j, _)]
    exact hv.add (ih (by omega))

theorem chapter_ok (G n k a f) (hn : n ≤ 8) :
    Means (each (f ∘ unroll) k) (chapter G n k a)
      (∑ u ∈ range a, ∑ j ∈ range n, (G (64*k+u) j:ℝ)*f (idx j (64*k+u))) := by
  induction a with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ a ih =>
    rw [sum_range_succ,add_comm (∑ u ∈ range a, _)]
    exact (levels_ok G n k a n f hn).add ih

theorem repeated (a n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n*a), f i = ∑ k ∈ range a, ∑ j ∈ range n, f (n*k+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]

theorem read_sections (G m n f) (hn : n ≤ 8) :
    Readout m (f ∘ unroll) (sections G n) (series G (64*m) n f) :=
  ⟨_,fun k _ => chapter_ok G n k 64 f hn,(repeated m 64 (fun u => ∑ j ∈ range n, (G u j:ℝ)*f (idx j u))).symm⟩

end XY.Square.Dots.Prism
