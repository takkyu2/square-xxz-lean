module

public import XXZ.CohortLane

/-!
# Simultaneous reduction in common spatial coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset SquareBand.Gram

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

variable {u v : World → ℝ}

def Carries (n i : ℕ) (D : Index) (a : Report) (u : World → ℝ) :=
  ∀ᶠ w in large, Means (pick n i (value D w)) a (u w)

theorem Carries.add (ha : Carries n i D a u) (hb : Carries n i D b v) :
    Carries n i D (sumR a b) (fun w => u w + v w) := by
  filter_upwards [ha,hb] with w h h' using h.add h'

theorem Carries.mul (ha : Carries n i D a u) (c : ℤ) :
    Carries n i D (mulR c a) (fun w => (c:ℝ) * u w) :=
  ha.mono fun _ h => h.mul c

theorem Carries.test {c : Bool} (ha : c = true → Carries n i D a u) :
    Carries n i D (testR c a) u := by
  by_cases h : c = true
  · exact (ha h).mono fun _ hw => Means.test fun _ => hw
  exact Eventually.of_forall fun _ => Means.test fun h' => False.elim (h h')

theorem Owns.zero (ha : Owns n i a x) (h : closed a) : x = 0 := by
  have he := ha (fun _ => 1) 0
  rw [show stamp n 0 a = a by simp [stamp,up,Nat.mul_eq],mul_one] at he
  exact he.done h

def token (n : ℕ) (a : Report) (B : Book) (D : Index) (k i j l : ℕ) (c : ℤ) :=
  let t := B.locations.data i
  let e := B.patterns.data j
  testR (Nat.ble (Nat.succ i) B.locations.size && Nat.ble (Nat.succ j) B.patterns.size &&
    Atlas.pairTest t e && Nat.beq (lhs t e) k && Nat.beq (rhs t e) (D l)) (stamp n l (mulR c a))

theorem token_ok (ha : Owns n m a x) (B D k i j l c) :
    Carries n m D (token n a B D k i j l c) (fun w => x * ((c:ℝ)*moment w (unpack k))) := by
  apply Carries.test
  intro h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  filter_upwards [oriented (B.locations.get h.1.1.1.1) (B.patterns.get h.1.1.1.2)
    h.1.1.2] with w hw
  rw [← h.1.2,hw,h.2,mul_left_comm,← mul_assoc]
  exact ha.mul c (value D w) l

def consult (n : ℕ) (a : Report) (B : Book) (D : Index) (k z : ℕ) (c : ℤ) :=
  token n a B D k (Nat.land z 262143) (Nat.land (Nat.shiftRight z 18) 32767)
    (Nat.shiftRight z 33) c

def reduce (n : ℕ) (a : Report) (B : Book) (D : Index) (p : ℕ) (H : Index) :
    Lin (Pairs ℕ) → ℕ → Report
  | [], _ => blank
  | b::u, i => sumR (consult n a B D (matchKey p b.1) (H i) b.2)
      (reduce n a B D p H u (Nat.succ i))

theorem reduce_ok (ha : Owns n m a x) (B D p H) (l : Lin (Pairs ℕ)) (i)
    (h : l.all fun z => small d z.1) :
    Carries n m D (reduce n a B D p H l i)
      (fun w => x * val (fun u => moment w (carry (picture p d) u)) l) := by
  induction l generalizing i with
  | nil =>
    simp only [val,total_nil,mul_zero]
    exact Eventually.of_forall fun _ => means_blank
  | cons b l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have he := token_ok ha B D (matchKey p b.1) (Nat.land (H i) 262143)
      (Nat.land (Nat.shiftRight (H i) 18) 32767) (Nat.shiftRight (H i) 33) b.2
    rw [match_eq _ h.1] at he
    simp only [val,total_cons,mul_add]
    exact he.add (ih _ h.2)

def interpret (n : ℕ) (a : Report) (B : Book) (D : Index) (H : Index) (r : Proof) (p X Y i : ℕ) :=
  testR (Nat.beq (tileKey p r.T.left) X && Nat.beq (tileKey p r.T.right) Y &&
    imageOk p r.n 0) (reduce n a B D p H r.T.rhs i)

theorem interpret_ok (ha : Owns n m a x) (B D H r p X Y i) :
    Carries n m D (interpret n a B D H r p X Y i) (fun w => x * full w (tile X) (tile Y)) := by
  apply Carries.test
  intro hh
  have hs := r.bound
  simp only [Template.sized,Bool.and_eq_true] at hs
  simp only [Bool.and_eq_true,Nat.beq_eq] at hh
  filter_upwards [fast_ok r.valid (picture_inj hh.2),
    reduce_ok ha B D p H _ i hs.2] with w hw h'
  rw [← hh.1.1,← hh.1.2,tile_eq _ hs.1.1,tile_eq _ hs.1.2,hw]
  exact h'

def single (n : ℕ) (a : Report) (B : Book) (D : Index) (s : Script) (X Y i : ℕ) :=
  bif closed a then blank else
  let v := s.calls i
  let j := Nat.land v 4095
  interpret n a B D s.words (B.rules j) (assign X Y (B.extra j)) X Y (Nat.shiftRight v 12)

theorem single_ok (ha : Owns n m a x) (B D s X Y i) :
    Carries n m D (single n a B D s X Y i) (fun w => x * full w (tile X) (tile Y)) := by
  simp only [single,cond_eq_ite]
  split
  · next h =>
      simp only [ha.zero h,zero_mul]
      exact Eventually.of_forall fun _ => means_blank
  exact interpret_ok ha ..

end XY.Square.Dots.Cohort
