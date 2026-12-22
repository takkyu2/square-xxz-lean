module

public import XXZ.BandsRoll

/-!
# Accumulating all annuli on a fixed denominator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def measure (N R : ℕ) (T : Chart) (c : ℤ) (a : ℝ) : Bill :=
  fun M r => a + (value T c M r + (R:ℝ)^2 * rounding)/(N:ℝ)^2

def Account (P : Program) (N R : ℕ) (a : ℝ) (v : Note) :=
  ∃ T : Chart, Size T ((R:ℤ)^2*2^417) ∧ v.1 = foldPrice T ∧
    Billed N R P (measure N R T v.2 a)

theorem Account.begin {P : Program} {N R : ℕ} (hN : 0 < N) (hR : R ≤ N)
    (hv : ∀ x y k, screen P x y k ≤ 10)
    (hl : 120*(N:ℝ)*R + 360000000*(R:ℝ)^2 ≤ (N:ℝ)^2*a) :
    Account P N R a (0,0) := by
  refine ⟨0,?_,?_,(Billed.start hN hR hv hl).weaken ?_⟩
  · intro k _ i _ j _
    simp only [Pi.zero_apply,abs_zero]
    positivity
  · simp [foldPrice,Strip.Lanes.form,lanes]
  · intro M r _ _
    have he (k : ℕ) : whole (mirror 0 k) = 0 := by ext; simp [whole,mirror]
    simp only [measure,value,oddTerms,he,map_zero,add_zero,Int.cast_zero,zero_div,zero_mul,
      zero_add,le_add_iff_nonneg_right]
    unfold rounding
    positivity

def bump (x y : Note) (d : ℕ) : Note :=
  (x.1+(d:ℤ)^2*y.1,x.2+(d:ℤ)^2*y.2)

theorem measure_eq (f g : Chart) (x y : ℤ) (M : Moments) (r a : ℝ)
    {s d m : ℕ} (hm : 0 < m) (hd : 0 < d) :
    measure (m*d) (s*d) f x a M r +
      (value g y M r + 3*(s:ℝ)^2*rounding)/(m:ℝ)^2 =
    measure (m*d) (2*(s*d)) (f + times (d^2) g) (x+(d:ℤ)^2*y) a M r := by
  unfold measure
  rw [← Nat.cast_pow (α:=ℤ) d 2,value_mix]
  push_cast
  field_simp
  ring

set_option exponentiation.threshold 512 in
theorem Account.advance {P : Program} {N R s d : ℕ} {x y : Note}
    (h : Account P N R a x) (hp : paid P n s y) (hs : 2*s ≤ 2^n)
    (hd : 0 < d) (hn : N=2^n*d) (hr : R=s*d) :
    Account P N (2*R) a (bump x y d) := by
  obtain ⟨f,hf,ef,hb⟩ := h
  obtain ⟨g,Q,hg,eg,hc,hh⟩ := hp.collect
  refine ⟨f+times (d^2) g,?_,?_,(hb.add hc (by positivity) hs hd hn hr).weaken ?_⟩
  · apply (plus_size hf (times_size hg _)).relax
    rw [hr]
    push_cast
    apply le_of_eq
    ring
  · rw [fold_mix,bump]
    simp only [ef,eg,Nat.cast_pow]
  · intro M r _ _
    rw [hh,hn,hr]
    exact le_of_eq (measure_eq _ _ _ _ _ _ _ (by positivity) hd)

end XY.Square.Bands.Ledger
