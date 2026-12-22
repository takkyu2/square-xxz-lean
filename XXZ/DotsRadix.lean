module

public import XXZ.DotsAlias

/-!
# Exact recovery of signed moment coefficients from a bounded radix evaluation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def radix : ℤ := 2^128

def poly (l : Lin ℕ) : ℤ := total l fun a => a.2 * radix ^ a.1
def size (l : Lin ℕ) : ℕ := total l fun a => a.2.natAbs
def unitTerm (l : Lin ℕ) : ℤ := total l fun a => if a.1 = 0 then a.2 else 0

def quotient (l : Lin ℕ) : Lin ℕ :=
  l.map (fun a => (a.1-1,if a.1 = 0 then 0 else a.2))

theorem strip (l : Lin ℕ) :
    poly l = unitTerm l + radix * poly (quotient l) := by
  simp only [poly,unitTerm,quotient,total_map,← total_mul,← total_add]
  apply total_eq
  rintro ⟨n,x⟩ _
  cases n <;> simp [pow_succ]; ring

theorem unroll (l : Lin ℕ) (q : ℕ → ℝ) :
    val q l = (unitTerm l:ℝ) * q 0 + val (fun i => q (i+1)) (quotient l) := by
  induction l with
  | nil => simp [val,unitTerm,quotient]
  | cons a l ih =>
    simp only [val,unitTerm,quotient,List.map_cons,total_cons,Int.cast_add] at ih ⊢
    rcases a with ⟨n,x⟩
    rw [ih]
    cases n <;> simp <;> ring

theorem unit_abs (l) : (unitTerm l).natAbs ≤ size l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    change (Int.natAbs ((if a.1 = 0 then a.2 else 0) + unitTerm l)) ≤ a.2.natAbs + size l
    apply (Int.natAbs_add_le ..).trans
    exact Nat.add_le_add (by split <;> simp) ih

theorem quotient_size (l) : size (quotient l) ≤ size l := by
  simp only [size,quotient,total_map]
  unfold total
  apply List.sum_le_sum
  intro a _
  split <;> simp

theorem depth_exists (l : Lin ℕ) : ∃ n, ∀ a ∈ l, a.2 ≠ 0 → a.1 < n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+a.1+1,fun b hb h => ?_⟩
    rcases List.mem_cons.mp hb with rfl|h'
    · omega
    · specialize hn _ h' h; omega

theorem radix_val (q : ℕ → ℝ) (l : Lin ℕ) (h : poly l = 0)
    (hs : (size l:ℤ) < radix) : val q l = 0 := by
  obtain ⟨n,hn⟩ := depth_exists l
  induction n generalizing l q with
  | zero =>
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have he : a.2 = 0 := by by_contra he; exact Nat.not_lt_zero _ (hn _ ha he)
    simp [he]
  | succ n ih =>
    rw [strip] at h
    have hu := unit_abs l
    have h₀ : unitTerm l = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=radix)
      · exact ⟨-poly (quotient l),by rw [mul_neg]; linarith⟩
      omega
    have hr : 0 < radix := by unfold radix; positivity
    rw [h₀,zero_add] at h
    rw [unroll,h₀,Int.cast_zero,zero_mul,zero_add]
    refine ih _ _ ((mul_eq_zero.mp h).resolve_left hr.ne') ?_ ?_
    · have hq := quotient_size l; omega
    · intro a ha hn'
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      by_cases he : b.1 = 0
      · simp [he] at hn'
      have he' : b.2 ≠ 0 := by simpa [he] using hn'
      specialize hn _ hb he'
      dsimp
      omega

end XY.Square.Dots
