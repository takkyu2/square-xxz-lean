module

public import XXZ.DotsRadix

/-!
# Checked linear combinations with a certified total absolute weight
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

structure Report where
  ok : Bool
  out : ℤ
  cost : ℕ

def blank : Report := ⟨true,0,0⟩
def sumR (a b : Report) : Report := ⟨a.ok && b.ok,a.out+b.out,Nat.add a.cost b.cost⟩
def mulR (x : ℤ) (a : Report) : Report := ⟨a.ok,x*a.out,Nat.mul x.natAbs a.cost⟩
def testR (b : Bool) (a : Report) : Report := ⟨b && a.ok,a.out,a.cost⟩
def monomial (i : ℕ) (x : ℤ) : Report :=
  ⟨true,x*Int.ofNat (Nat.shiftLeft 1 (Nat.mul 128 i)),x.natAbs⟩

def Means (q : ℕ → ℝ) (a : Report) (z : ℝ) : Prop :=
  a.ok = true → ∃ l, a.out = poly l ∧ size l ≤ a.cost ∧ val q l = z

variable {q : ℕ → ℝ} {a b : Report} {r s : ℝ}

theorem means_blank : Means q blank 0 := fun _ => ⟨[],rfl,le_rfl,rfl⟩

theorem means_mono (i : ℕ) (x : ℤ) : Means q (monomial i x) ((x:ℝ)*q i) := by
  intro _
  refine ⟨[(i,x)],?_,?_,?_⟩
  · change x * ((1 <<< (128*i) : ℕ):ℤ) = x * radix^i + 0
    rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,add_zero,radix]
  · simp [size,monomial]
  · simp [val]

theorem Means.add (ha : Means q a r) (hb : Means q b s) : Means q (sumR a b) (r+s) := by
  intro h
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨l,el,cl,vl⟩ := ha hl
  obtain ⟨m,em,cm,vm⟩ := hb hr
  refine ⟨l++m,?_,?_,?_⟩
  · simp only [sumR,el,em,poly,total_append]
  · simpa only [size,total_append,sumR,Nat.add_eq] using Nat.add_le_add cl cm
  · simp only [val,total_append] at vl vm ⊢; rw [vl,vm]

theorem Means.mul (ha : Means q a r) (x : ℤ) : Means q (mulR x a) ((x:ℝ)*r) := by
  intro h
  obtain ⟨l,el,cl,vl⟩ := ha h
  refine ⟨l.map (fun t => (t.1,x*t.2)),?_,?_,?_⟩
  · simp only [mulR,el,poly,total_map,mul_assoc,total_mul]
  · simp only [size,total_map,Int.natAbs_mul,total_mul]
    exact Nat.mul_le_mul_left _ cl
  · rw [← vl]
    simp only [val,total_map,Int.cast_mul,mul_assoc,total_mul]

theorem Means.test {c : Bool} (ha : c = true → Means q a r) : Means q (testR c a) r :=
  fun h => ha (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2

def closed (a : Report) : Bool :=
  a.ok && (a.out == 0) && Nat.ble a.cost (2^128-1)

theorem Means.done (ha : Means q a r) (h : closed a) : r = 0 := by
  simp only [closed,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at h
  obtain ⟨l,el,cl,vl⟩ := ha h.1.1
  have hc := h.2
  rw [← vl]
  exact radix_val _ _ (el.symm.trans h.1.2) (by norm_num [radix] at hc ⊢; omega)

def Comes (D : Index) (a : Report) (z : World → ℝ) :=
  ∀ᶠ w in large, Means (value D w) a (z w)

variable {D : Index} {u v : World → ℝ}

theorem Comes.add (ha : Comes D a u) (hb : Comes D b v) :
    Comes D (sumR a b) (fun w => u w + v w) := by
  filter_upwards [ha,hb] with w h h' using h.add h'

theorem Comes.mul (ha : Comes D a u) (x : ℤ) :
    Comes D (mulR x a) (fun w => (x:ℝ) * u w) :=
  ha.mono fun _ h => h.mul x

theorem Comes.test {c : Bool} (ha : c = true → Comes D a u) : Comes D (testR c a) u := by
  by_cases h : c = true
  · exact (ha h).mono fun _ hw => Means.test fun _ => hw
  exact Eventually.of_forall fun _ => Means.test fun h' => False.elim (h h')

end XY.Square.Dots
