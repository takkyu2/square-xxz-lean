module

public import XXZ.AtlasStation

/-!
# Bounding all uncollected spatial coefficients by their weighted absolute sum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}
  {F : Family} {p q : Region} {x y : World → ℝ}

def front (c e : ℤ) : Pages
  | 0 => sumR (monomial 0 (-c)) (monomial 1 e)
  | _+1 => blank

theorem front_ok (c e : ℤ) (hn : 0 < n) (h0 : D 0 = 0)
    (h1 : unpack (D 1) = [(0,step true)]) (w) :
    Amount D n (front c e) w (-(c:ℝ)-(4*e:ℝ)*target w) := by
  let x := ((-c:ℤ):ℝ)*value D w 0 + (e:ℝ)*value D w 1
  refine ⟨fun i => if i = 0 then x else 0,?_,?_⟩
  · rintro (_|i) _
    · exact (means_mono _ _).add (means_mono _ _)
    exact means_blank
  · have hz : value D w 0 = 1 := by
      simp only [value,h0]
      change (ev w.ψ (1 : Op (Site w.L))).re = 1
      rw [ev_one,w.hg.1,Complex.ofReal_one,Complex.one_re]
    simp only [sum_ite_eq',mem_range,hn,ite_true,x,hz,unit_near h1,Int.cast_neg]
    ring

def bill (r : ℕ → ℤ) : Pages := fun k => TableSum (fun i => r (512*k+i)) 512

def rate (D : Index) (r : ℕ → ℤ) (k : ℕ) :=
  normSum (page D k) (fun i => r (512*k+i)) 512

def rates (D : Index) (r : ℕ → ℤ) (f : Index) (k : ℕ) :=
  Nat.ble (rate D r k) (f k)

def sumNat (f : Index) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (f n) (sumNat f n)

theorem sumNat_eq (f : Index) (n) : (sumNat f n:ℝ) = ∑ k ∈ range n, (f k:ℝ) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat,Nat.add_eq,Nat.cast_add,ih,sum_range_succ,add_comm]

theorem bill_ok {r : ℕ → ℤ} {f : Index} (h : Verified (rates D r f) 0 n) (w : World) :
    ∃ x, Amount D n (bill r) w x ∧ x ≤ sumNat f n := by
  have hr (k) := l1 (page D k) (fun i => r (512*k+i)) 512 w
  choose y hy hz using hr
  refine ⟨_,⟨y,fun k _ => hy k,rfl⟩,?_⟩
  rw [sumNat_eq]
  refine sum_le_sum fun k hk => (hz k).trans ?_
  exact Nat.cast_le.mpr (Nat.ble_eq.mp (h k (Nat.zero_le _) (by simpa using mem_range.mp hk)))

def balance (t : ℤ) (a b : Pages) (c e : ℤ) (r : ℕ → ℤ) :=
  join (join (join (times t a) (times (-3) b)) (front c e)) (bill r)

theorem spatial_test {t c e : ℤ} {a b : Pages} {r f}
    (hn : 0 < n) (h0 : D 0 = 0) (h1 : unpack (D 1) = [(0,step true)])
    (ha : Gives D n a x) (hb : Earns D n b)
    (hr : Verified (rates D r f) 0 n) (hc : Verified (closed ∘ balance t a b c e r) 0 n) :
    ∀ᶠ w in large, w.Iso → (c:ℝ)+4*e*target w-sumNat f n ≤ (t:ℝ)*x w := by
  filter_upwards [ha,hb] with w hw h' hi
  obtain ⟨y,hy,hy'⟩ := h' hi
  obtain ⟨z,hz,hz'⟩ := bill_ok hr w
  have hu := ((((hw.mul t).add (hy.mul (-3))).add (front_ok c e hn h0 h1 w)).add hz).done hc
  push_cast at hu
  linarith only [hu,hy',hz']

end XY.Square.Dots.Atlas
