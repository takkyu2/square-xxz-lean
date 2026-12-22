module

public import XXZ.TileCost

/-!
# Finite nonnegative strip amplitudes and the overlap at a fixed boundary row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Real

variable {X : Type} [AddCommGroup X] {h : ℕ}

abbrev Tape (X : Type) := ℕ → X

structure Trial (X : Type) [AddCommGroup X] where
  live : Finset (Tape X)
  amp : Tape X → ℝ
  good : ∀ s, s ∈ live ↔ 0 < amp s
  nn : ∀ s, 0 ≤ amp s
  one : ∑ s ∈ live, (amp s)^2 = 1

def Short (h : ℕ) (s : Tape X) := ∀ i, h < i → s i = 0

def side (b : Bool) (h i : ℕ) := if b then 2*h-i else i

def half (b : Bool) (h : ℕ) (s : Tape X) : Tape X :=
  fun i => if i ≤ h then s (side b h i) else 0

def bindRows (h : ℕ) (s t : Tape X) : Tape X :=
  fun i => if i ≤ h then s i else if i ≤ 2*h then t (2*h-i) else 0

variable {s t : Tape X}

theorem side_middle (b h) : side b h h = h := by cases b <;> simp [side]; omega

theorem side_le (b) {i : ℕ} (hi : i ≤ h) : side b h i ≤ 2*h := by
  cases b <;> simp [side]; omega

theorem half_add (b h) (s t : Tape X) : half b h (s+t) = half b h s + half b h t := by
  funext i
  simp only [half,Pi.add_apply]
  split <;> simp

@[simp] theorem half_zero (b h) : half b h (0 : Tape X) = 0 := by ext; simp [half]

@[simp] theorem half_short (b h) (s : Tape X) : Short h (half b h s) := by
  intro i hi; simp [half,hi.not_ge]

@[simp] theorem half_mid (b h) (s : Tape X) : half b h s h = s h := by simp [half,side_middle]

@[simp] theorem bind_short (h) (s t : Tape X) : Short (2*h) (bindRows h s t) := by
  intro i hi
  simp [bindRows,hi.not_ge,show ¬ i ≤ h by omega]

theorem half_bind_left (hs : Short h s) (t : Tape X) :
    half false h (bindRows h s t) = s := by
  funext i
  by_cases hi : i ≤ h
  · simp [half,side,bindRows,hi]
  simp [half,hi,hs i (by omega)]

theorem half_bind_right (ht : Short h t) (he : s h = t h) :
    half true h (bindRows h s t) = t := by
  funext i
  rcases lt_trichotomy i h with hi|rfl|hi
  · simp [half,side,bindRows,hi.le,show ¬ 2*h-i ≤ h by omega,
      show 2*h-i ≤ 2*h by omega,show 2*h-(2*h-i) = i by omega]
  · rw [half_mid]; simp [bindRows,he]
  simp [half,hi.not_ge,ht i hi]

theorem bind_half (hs : Short (2*h) s) :
    bindRows h (half false h s) (half true h s) = s := by
  funext i
  by_cases hi : i ≤ h
  · simp [bindRows,hi,side,half]
  by_cases hj : i ≤ 2*h
  · simp [bindRows,hi,hj,half,side,show 2*h-i ≤ h by omega, show 2*h-(2*h-i) = i by omega]
  simp [bindRows,hi,hj,hs i (by omega)]

def sheet (b : Bool) (h : ℕ) (u v : Tape X) :=
  if b then bindRows h v u else bindRows h u v

theorem sheet_short (b h) (u v : Tape X) : Short (2*h) (sheet b h u v) := by
  cases b <;> simp [sheet]

theorem sheet_left (b) (hs : Short h s) (he : s h = t h) :
    half b h (sheet b h s t) = s := by
  cases b
  · exact half_bind_left hs _
  exact half_bind_right hs he.symm

theorem sheet_right (b) (ht : Short h t) (he : s h = t h) :
    half (!b) h (sheet b h s t) = t := by
  cases b
  · exact half_bind_right ht he
  exact half_bind_left ht _

theorem sheet_mid (b) (he : s h = t h) : sheet b h s t h = s h := by
  cases b <;> simp [sheet,bindRows,he]

theorem sheet_side (b) {i} (hi : i ≤ h) (he : s h = t h) :
    sheet b h s t (side b h i) = s i := by
  cases b
  · simp [sheet,bindRows,side,hi]
  rcases hi.eq_or_lt with rfl|hi
  · rw [side_middle,sheet_mid _ he]
  simp [sheet,bindRows,side,show ¬ 2*h-i ≤ h by omega,show 2*h-i ≤ 2*h by omega,
    show 2*h-(2*h-i) = i by omega]

namespace Trial

variable (f : Trial X)

def Fits (f : Trial X) (h : ℕ) := ∀ s ∈ f.live, Short h s

def jump (u : Tape X) := ∑ s ∈ f.live, f.amp s * f.amp (s+u)

def entry (h : ℕ) (x : X) (u : Tape X) :=
  ∑ s ∈ f.live, if s h = x then f.amp s * f.amp (s+u) else 0

def row (h : ℕ) (x : X) := f.entry h x 0

theorem row_eq (h : ℕ) (x : X) :
    f.row h x = ∑ s ∈ f.live, if s h = x then (f.amp s)^2 else 0 := by
  simp only [row,entry,add_zero,sq]

theorem entry_nn (h) (x : X) (u) : 0 ≤ f.entry h x u := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact mul_nonneg (f.nn _) (f.nn _)
  exact le_rfl

theorem jump_nn (u) : 0 ≤ f.jump u :=
  sum_nonneg fun _ _ => mul_nonneg (f.nn _) (f.nn _)

theorem row_nn (h) (x) : 0 ≤ f.row h x := f.entry_nn _ _ _

theorem row_pos (h : ℕ) (hs : s ∈ f.live) : 0 < f.row h (s h) := by
  rw [row_eq]
  refine sum_pos' (fun i _ => ite_nonneg (sq_nonneg _) le_rfl) ⟨s,hs,?_⟩
  simpa using pow_pos ((f.good s).mp hs) 2

theorem dead (hs : s ∉ f.live) : f.amp s = 0 :=
  le_antisymm (le_of_not_gt (mt (f.good _).mpr hs)) (f.nn _)

end Trial

end XY.Square.Weld
