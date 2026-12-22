module

public import XXZ.ColorShare

/-!
# Positivity of the moment coefficients delivered by an integer Gram file
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

open Spins

variable {b : Sector} {j k i : ℕ} {l v : Terms}

open Cohort

variable {D E : Index} {a a' : Report} {p q r : List Row} {u v : Row} {i j m n : ℕ}

def subaccount (f : ℕ → ℤ) (k : ℕ) : Terms :=
  (List.range 512).map fun j => (slot (512*k+j),f (512*k+j))

def account (f : ℕ → ℤ) (m : ℕ) := (List.range m).flatMap (subaccount f)

theorem subaccount_eq (f k D w) :
    suma (subaccount f k) (mon D w (ratio w)) =
      ∑ j ∈ range 512, (f (512*k+j):ℝ) * view (component D w) k j := by
  rw [subaccount,suma,total_map]
  simp only [view,component]
  rw [Dots.total,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem recorded (hi : i < n) (f : Index) (q : ℕ → ℝ) (j : ℕ) :
    Means (Cohort.pick n i q) (inventory n f j) (∑ t ∈ range j, (item i f t:ℝ)*q t) := by
  induction j with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ j ih =>
    rw [sum_range_succ,add_comm (∑ t ∈ range j, _)]
    exact (own_packet hi (f j) q j).add ih

def Nonnegative (D : Index) (m : ℕ) (r : ℕ → ℤ) :=
  ∀ᶠ w in large, 0 ≤ suma (account r m) (mon D w (ratio w))

theorem verified_account {P : Pages} {f : Index} (hi : i < n)
    (hp : Plus n i D m P) (hc : Verified (Cohort.fits n P f) 0 m) :
    Nonnegative D m (item i f) := by
  filter_upwards [hp] with w hw
  obtain ⟨y,⟨g,hg,ey⟩,hy⟩ := hw
  refine hy.trans_eq ?_
  rw [← ey,account,suma,total_flat]
  rw [Dots.total,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine sum_congr rfl fun k hk => ?_
  change g k = suma (subaccount (item i f) k) (mon D w (ratio w))
  rw [subaccount_eq]
  have h := recorded hi (fun j => f (512*k+j)) (view (component D w) k) 512
  have hz := ((hg k (mem_range.mp hk)).add (h.mul (-1))).done
    (hc k (Nat.zero_le _) (by simpa using mem_range.mp hk))
  push_cast at hz
  rw [neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at hz
  exact hz

end XY.Square.Dots.SpinForm
