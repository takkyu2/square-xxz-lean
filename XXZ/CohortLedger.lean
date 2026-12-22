module

public import XXZ.CohortShare
public import XXZ.AtlasDebit

/-!
# Separating all the Gram coefficients by a checked page total
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

def inventory (n : ℕ) (f : Index) : ℕ → Report
  | 0 => blank
  | j+1 => sumR (stamp n j (packet n (f j))) (inventory n f j)

def item (i : ℕ) (f : Index) := fun j => readAt (f j) i

theorem same (hi : i < n) (f : Index) (j : ℕ) (v : ℕ → ℝ) :
    ∃ x, Means (pick n i v) (inventory n f j) x ∧ Means v (TableSum (item i f) j) x := by
  induction j with
  | zero => exact ⟨0,means_blank,means_blank⟩
  | succ j ih =>
    obtain ⟨u,h,g⟩ := ih
    exact ⟨_,(own_packet hi (f j) v j).add h,(means_mono j (item i f j)).add g⟩

def record (n : ℕ) (f : Index) (k : ℕ) :=
  inventory n (fun j => f (512*k+j)) 512

def fits (n : ℕ) (a : Pages) (f : Index) (k : ℕ) :=
  closed (sumR (a k) (mulR (-1) (record n f k)))

theorem financial {p : Pages} {f : Index} (hi : i < n)
    (ha : Profit n i D m p) (hh : Verified (fits n p f) 0 m) :
    Profits D m (bill (item i f)) := by
  filter_upwards [ha] with w hw
  obtain ⟨y,⟨g,hg,ey⟩,hy⟩ := hw
  refine ⟨_,⟨g,?_,ey⟩,hy⟩
  intro k hk
  obtain ⟨z,hz,hz'⟩ := same hi (fun j => f (512*k+j)) 512 (value (page D k) w)
  have h := ((hg k hk).add (hz.mul (-1))).done (hh k (Nat.zero_le _) (by simpa using hk))
  rw [show g k = z by push_cast at h; linarith]
  exact hz'

def matchesReport (p : Report) (a : ℤ) (n : ℕ) :=
  p.ok && (p.out == a) && Nat.beq p.cost n

structure Counted (p : Pages) (k : ℕ) where
  amount : Report
  verified : p k = amount

def count {p : Pages} {k : ℕ} (a : ℤ) (n : ℕ) (h : matchesReport (p k) a n) : Counted p k :=
  ⟨⟨true,a,n⟩,by
    simp only [matchesReport,Bool.and_eq_true,beq_iff_eq,Nat.beq_eq] at h
    rw [← h.1.1,← h.1.2,← h.2]⟩

def blend {p q k} (a : Counted p k) (b : Counted q k) : Counted (join p q) k :=
  ⟨sumR a.amount b.amount,congrArg₂ sumR a.verified b.verified⟩

def squareCount {p q r k} (a : Counted p k) (b : Counted q k) (c : Counted r k) :
    Counted (forms p q r) k :=
  blend (blend a (show Counted (Atlas.times 2 q) k from
    ⟨mulR 2 b.amount,congrArg (mulR 2) b.verified⟩)) c

theorem fit_page {n p f k} (h : Counted p k)
    (hc : closed (sumR h.amount (mulR (-1) (record n f k)))) :
    Verified (fits n p f) k 1 := by
  intro j ha hb
  have : j = k := by omega
  subst j
  rw [fits,h.verified]
  exact hc

end XY.Square.Dots.Cohort
