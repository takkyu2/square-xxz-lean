module

public import XXZ.TraceStamp

/-!
# Lookup of signed spatial moments, including zero coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Dots.Index} {l : List Term} {u v : ℕ}

def reject : Report := ⟨false,0,0⟩

def query (n i j : ℕ) : List Term → Report
  | [] => reject
  | a::t =>
    bif Nat.beq a.1 n && Nat.beq a.2.1 i && Nat.beq a.2.2.1 j then a.2.2.2
    else query n i j t

theorem Covers.query_ok (h : Covers D l) (n i j : ℕ) :
    Comes D (query n i j l) (label n (i,j)) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ he => Bool.noConfusion he
  | cons a l ih =>
    simp only [query,cond_eq_ite,Bool.and_eq_true,Nat.beq_eq]
    split
    · rename_i he
      rw [← he.1.1,← he.1.2,← he.2]
      exact h a List.mem_cons_self
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

def purchase (l : List Term) (n : ℕ) (z : Cell) (c : ℤ) : Report :=
  bif c == 0 then blank else
    mulR c (query n (max z.1.natAbs z.2.natAbs) (min z.1.natAbs z.2.natAbs) l)

theorem label_sym (w : World) (n : ℕ) (z : Cell) :
    label n (rep z) w = label n z w := by
  have he : rep (rep z) = rep z := by
    have h1 : 0 ≤ max |z.1| |z.2| := (abs_nonneg _).trans (le_max_left _ _)
    have h2 : 0 ≤ min |z.1| |z.2| := le_min (abs_nonneg _) (abs_nonneg _)
    have h3 : min |z.1| |z.2| ≤ max |z.1| |z.2| := min_le_max
    simp only [rep,abs_of_nonneg h1,abs_of_nonneg h2,max_eq_left h3,min_eq_right h3]
  rw [label,label,he]

theorem Covers.buy (h : Covers D l) (n : ℕ) (z : Cell) (c : ℤ) :
    Comes D (purchase l n z c) (fun w => (c:ℝ) * label n z w) := by
  simp only [purchase,cond_eq_ite,beq_iff_eq]
  split
  · rename_i he
    simp only [he,Int.cast_zero,zero_mul]
    exact Eventually.of_forall fun _ => means_blank
  filter_upwards [(h.query_ok n (max z.1.natAbs z.2.natAbs)
    (min z.1.natAbs z.2.natAbs)).mul c] with w hw
  rw [← label_sym w n z,rep]
  simpa only [Nat.cast_max,Nat.cast_min,Int.natCast_natAbs] using hw

def collect {α : Type} (r : α → Report) : List α → Report
  | [] => blank
  | a::s => sumR (r a) (collect r s)

theorem collect_ok {α : Type} (s : List α) {r : α → Report} {f : World → α → ℝ}
    (hr : ∀ a ∈ s, Comes D (r a) (fun w => f w a)) :
    Comes D (collect r s) (fun w => Dots.total s (f w)) := by
  induction s with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a s ih =>
    exact (hr a List.mem_cons_self).add (ih fun b hb => hr b (List.mem_cons_of_mem _ hb))

end XY.Square.Bands.Spins
