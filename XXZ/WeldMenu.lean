module

public import XXZ.WeldMark

/-!
# Accounting for sites and bonds after a strip reflection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Real

variable {X : Type} [AddCommGroup X] {h : ℕ}

open Trial

structure Menu (X : Type) where
  rows : Finset X
  price : X → ℝ
  horiz : Finset X
  units : Finset X

namespace Menu

variable (M : Menu X) (f : Trial X)

def pop (i : ℕ) := ∑ y ∈ M.rows, f.row i y * M.price y

def line (i : ℕ) := M.pop f i + 2 * ∑ x ∈ M.horiz, f.jump (mark i x)

def link (i j : ℕ) := 2 * ∑ x ∈ M.units, f.jump (send i j x)

def center (h : ℕ) := (∑ i ∈ Ico 1 h, M.line f i) +
  ∑ i ∈ Ico 1 (h-1), M.link f i (i+1)

def rimH (i : ℕ) := ∑ x ∈ M.horiz, ∑ y ∈ M.rows, f.cross i y (mark i x) (mark i x)

def rimV (i j : ℕ) := 2 * ∑ x ∈ M.units, ∑ y ∈ M.rows,
  f.cross i y (send i j x) (mark i (-x))

def rim (i j : ℕ) := M.pop f i / 2 + M.rimH f i + M.rimV f i j

def score (h : ℕ) := M.center f h + M.rim f 0 1 + M.rim f h (h-1)

variable {f}

theorem pop_eq (hf : f.Fits h) (b) {i} (hi : i ≤ h) :
    M.pop (join hf) (side b h i) = M.pop f i := by
  simp only [pop,Trial.marginal hf b hi]

theorem line_eq (hf : f.Fits h) (b) {i} (hi : i < h) :
    M.line (join hf) (side b h i) = M.line f i := by
  simp only [line,M.pop_eq hf b hi.le,inside_site hf b hi]

theorem link_comm (i j) : M.link f i j = M.link f j i := by
  unfold link
  exact congrArg (2 * ·) (sum_congr rfl fun x _ => f.send_symm i j x)

theorem link_eq (hf : f.Fits h) (b) {i j} (hi : i < h) (hj : j < h) :
    M.link (join hf) (side b h i) (side b h j) = M.link f i j := by
  simp only [link,inside_link hf b hi hj]

theorem rim_eq (hf : f.Fits h) (b) {i j} (hi : i < h) (hj : j < h) (hne : i ≠ j) :
    M.rim (join hf) (side b h i) (side b h j) = M.rim f i j := by
  have he : side b h i ≠ side b h j := by
    cases b <;> simp [side] <;> omega
  have ha (x : X) := interior_entry hf b (short_mark (side_le b hi.le) x)
    (half_mark b hi.le x) (half_off b hi x) hi.le
  have hb (x : X) := interior_entry hf b
    (short_send (side_le b hi.le) (side_le b hj.le) x)
    (half_send b hi.le hj.le x) (half_away b hi hj x) hi.le
  simp only [rim,M.pop_eq hf b hi.le,rimH,rimV,cross,ha,hb,Trial.marginal hf b hi.le]
  simp [mark,send,he,hne]

theorem shared_line (hf : f.Fits h) (ha : f.Meets M.rows) :
    M.line (join hf) h = M.pop f h + 2 * M.rimH f h := by
  have he := M.pop_eq hf false (le_refl h)
  rw [side_middle] at he
  simp only [line,he,rimH,seam_site hf ha]

theorem shared_link (hf : f.Fits h) (ha : f.Meets M.rows) (b) {j} (hj : j < h) :
    M.link (join hf) h (side b h j) = M.rimV f h j := by
  simp only [link,rimV,seam_link hf ha b hj]

theorem lines (hf : f.Fits h) (ha : f.Meets M.rows) (hh : 2 ≤ h) :
    ∑ i ∈ Ico 1 (2*h), M.line (join hf) i =
      2 * ∑ i ∈ Ico 1 h, M.line f i + (M.pop f h + 2 * M.rimH f h) := by
  have h₁ : ∑ i ∈ Ico 1 h, M.line (join hf) i = ∑ i ∈ Ico 1 h, M.line f i :=
    sum_congr rfl fun _ hi => M.line_eq hf false (mem_Ico.mp hi).2
  have h₂ : ∑ i ∈ Ico (h+1) (2*h), M.line (join hf) i = ∑ i ∈ Ico 1 h, M.line f i := by
    have he := sum_Ico_reflect (M.line (join hf)) 1 (show h ≤ 2*h+1 by omega)
    rw [show 2*h+1-h = h+1 by omega,show 2*h+1-1 = 2*h by omega] at he
    rw [← he]
    exact sum_congr rfl fun _ hi => M.line_eq hf true (mem_Ico.mp hi).2
  rw [← sum_Ico_consecutive _ (show 1 ≤ h+1 by omega) (show h+1 ≤ 2*h by omega),
    sum_Ico_succ_top (show 1 ≤ h by omega),h₁,h₂,M.shared_line hf ha]
  ring

theorem links (hf : f.Fits h) (ha : f.Meets M.rows) (hh : 2 ≤ h) :
    ∑ i ∈ Ico 1 (2*h-1), M.link (join hf) i (i+1) =
      2 * ∑ i ∈ Ico 1 (h-1), M.link f i (i+1) + 2 * M.rimV f h (h-1) := by
  let g := fun i => M.link (join hf) i (i+1)
  have h₁ : ∑ i ∈ Ico 1 (h-1), g i = ∑ i ∈ Ico 1 (h-1), M.link f i (i+1) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_Ico.mp hi
    exact M.link_eq hf false (show i < h by omega) (show i+1 < h by omega)
  have h₂ : ∑ i ∈ Ico (h+1) (2*h-1), g i = ∑ i ∈ Ico 1 (h-1), M.link f i (i+1) := by
    have he := sum_Ico_reflect g 1 (show h-1 ≤ 2*h-1+1 by omega)
    rw [show 2*h-1+1-(h-1) = h+1 by omega,show 2*h-1+1-1 = 2*h-1 by omega] at he
    rw [← he]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Ico.mp hi
    dsimp [g]
    rw [link_comm,show 2*h-1-i+1 = side true h i by simp [side]; omega,
      show 2*h-1-i = side true h (i+1) by simp [side]; omega]
    exact M.link_eq hf true (by omega) (by omega)
  have h₃ : g (h-1) = M.rimV f h (h-1) := by
    dsimp [g]
    rw [show h-1+1 = h by omega,link_comm]
    exact M.shared_link hf ha false (by omega)
  have h₄ : g h = M.rimV f h (h-1) := by
    dsimp [g]
    rw [show h+1 = side true h (h-1) by simp [side]; omega]
    exact M.shared_link hf ha true (by omega)
  change (∑ i ∈ Ico 1 (2*h-1), g i) = _
  have he := sum_Ico_succ_top (show 1 ≤ h-1 by omega) g
  rw [show h-1+1 = h by omega,h₁,h₃] at he
  rw [← sum_Ico_consecutive g (show 1 ≤ h+1 by omega) (show h+1 ≤ 2*h-1 by omega),
    sum_Ico_succ_top (show 1 ≤ h by omega),he,h₂,h₄]
  ring

theorem center_join (hf : f.Fits h) (ha : f.Meets M.rows) (hh : 2 ≤ h) :
    M.center (join hf) (2*h) = 2*(M.center f h + M.rim f h (h-1)) := by
  rw [center,M.lines hf ha hh,M.links hf ha hh,center,rim]
  ring

theorem score_join (hf : f.Fits h) (ha : f.Meets M.rows) (hh : 2 ≤ h) :
    M.score (join hf) (2*h) = 2 * M.score f h := by
  have he (b) := M.rim_eq hf b (show 0 < h by omega) (show 1 < h by omega) (by decide)
  have ht := he true
  simp only [side,ite_true,Nat.sub_zero] at ht
  rw [score,M.center_join hf ha hh,ht,score,show M.rim (join hf) 0 1 = _ from he false]
  ring

end Menu

end XY.Square.Weld
