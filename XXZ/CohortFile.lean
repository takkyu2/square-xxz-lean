module

public import XXZ.CohortArea
public import XXZ.CohortPacket

/-!
# Moving a simultaneous computation to the individual moment ledgers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

structure File where
  labels : Index
  data : Index
  offset : Index

def File.atLane (s : File) (i : ℕ) : Slice := ⟨s.labels,fun j => readAt (s.data j) i,s.offset⟩

def span (s : File) (k : ℕ) := Nat.sub (s.offset (Nat.succ k)) (s.offset k)

def line (n : ℕ) (s : File) (k : ℕ) : ℕ → Report
  | 0 => blank
  | j+1 =>
    let t := Nat.add (s.offset k) j
    sumR (testR (Nat.beq (Nat.shiftRight (s.labels t) 9) k)
      (stamp n t (packet n (s.data t)))) (line n s k j)

def gatherAll (n : ℕ) (s : File) : ℕ → Report
  | 0 => blank
  | k+1 => sumR (line n s k (span s k)) (gatherAll n s k)

def agrees (m k : ℕ) (s : File) (r : Report) :=
  closed (sumR r (mulR (-1) (gatherAll m s k)))

theorem line_ok (hi : i < n) (D : Index) (s : File) (w k j) :
    Means (pick n i (value (D ∘ s.labels) w))
      (line n s k j) (subtotal D (s.atLane i) w k j) := by
  induction j with
  | zero => exact means_blank
  | succ j ih =>
    apply Means.add _ ih
    apply Means.test
    intro h
    let t := Nat.add (s.offset k) j
    have he := above_ok (s:=s.atLane i) (D:=D) (E:=none) (k:=k) (i:=t) h
    change (D ∘ s.labels) t = page D k (Nat.land (s.labels t) 511) at he
    have hh := own_packet hi (s.data t) (value (D ∘ s.labels) w) t
    rw [show value (D ∘ s.labels) w t = value (page D k) w (Nat.land (s.labels t) 511)
      by unfold value; rw [he]] at hh
    exact hh

theorem gather_ok (hi : i < n) (D : Index) (s : File) (w m) :
    Means (pick n i (value (D ∘ s.labels) w)) (gatherAll n s m)
      (∑ k ∈ range m, subtotal D (s.atLane i) w k (span s k)) := by
  induction m with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ k ih =>
    rw [sum_range_succ,add_comm (∑ i ∈ range k, _)]
    exact (line_ok hi D s w k (span s k)).add ih

theorem move {s : File} {v} (hi : i < n)
    (h : Carries n i (D ∘ s.labels) a v) (he : agrees n m s a) :
    Gives D m (spread (s.atLane i)) v := by
  filter_upwards [h] with w hw
  have hz := (hw.add ((gather_ok hi D s w m).mul (-1))).done he
  exact ⟨fun k => subtotal D (s.atLane i) w k (span s k),
    fun k _ => wideLine_ok D (s.atLane i) w k (span s k),by push_cast at hz; linarith⟩

variable {F : Group} {p q : Region}

def testCross (n : ℕ) (D : Index) (m : ℕ) (B : Book) (F : Group) (p q : Region)
    (d : ℕ) (s : Script) (l : File) :=
  agrees n m l (panel n B (D ∘ l.labels) s F d q p 0)

def testCorner (n : ℕ) (D : Index) (m : ℕ) (B : Book) (F : Group) (p : Region)
    (d : ℕ) (s : Script) (l : File) :=
  agrees n m l (triangle n B (D ∘ l.labels) s F d p 0)

theorem panel_done {B s l} (hi : i < n) (hq : Atlas.Good (F i) q)
    (h : testCross n D m B F p q d s l) :
    Cross D m (F i) p q (spread (l.atLane i)) :=
  move hi (panel_ok B (D ∘ l.labels) s d p 0 hi hq) h

theorem corner_done {B s l} (hi : i < n) (hf : Certified (F i)) (hp : Atlas.Good (F i) p)
    (h : testCorner n D m B F p d s l) : Cross D m (F i) p p (spread (l.atLane i)) :=
  move hi (triangle_ok B (D ∘ l.labels) s d 0 hi hf hp) h

end XY.Square.Dots.Cohort
