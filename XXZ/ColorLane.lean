module

public import XXZ.ColorFund
public import XXZ.CohortLedger

/-!
# Nonnegative matrix tests evaluated together with two polynomial degrees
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

abbrev Table := ℕ → Fund

def price (G : Table) (u v : Row) : ℕ → Report
  | 0 => blank
  | n+1 => sumR (monomial n ((G n).pay u v)) (price G u v n)

theorem price_at (G u v) (hk : k ≤ n) (i : ℕ) :
    Owns n i (price G u v k) (if i < k then ((G i).pay u v:ℝ) else 0) := by
  induction k with
  | zero => simp only [price,Nat.not_lt_zero,ite_false]; exact own_nil
  | succ k ih =>
    have hz := (own_digit (show k < n from hk) i ((G k).pay u v)).add (ih (by omega))
    by_cases hi : k=i
    · subst k
      simpa [price] using hz
    by_cases hj : i < k
    · simpa [price,hi,hj,show i < k+1 from by omega] using hz
    simpa [price,hi,hj,show ¬i < k+1 from by omega] using hz

theorem price_ok (G u v) (hi : i < n) :
    Owns n i (price G u v n) ((G i).pay u v:ℝ) := by
  simpa only [ite_eq_left hi] using price_at G u v (le_refl n) i

def slot (t : ℕ) := idx (Nat.land t 1) (Nat.shiftRight t 1)
def component (D : Index) (w : World) (t : ℕ) := mon D w (ratio w) (slot t)

def Proves (n i : ℕ) (D E : Index) (a : Report) (f : World → ℝ) :=
  ∀ᶠ w in large, Means (Cohort.pick n i (component D w ∘ E)) a (f w)

variable {f g : World → ℝ}

theorem Proves.add (ha : Proves n i D E a f) (hb : Proves n i D E a' g) :
    Proves n i D E (sumR a a') (fun w => f w + g w) := by
  filter_upwards [ha,hb] with w h h' using h.add h'

theorem Proves.mul (ha : Proves n i D E a f) (s : ℤ) :
    Proves n i D E (mulR s a) (fun w => (s:ℝ) * f w) :=
  ha.mono fun _ h => h.mul s

theorem Proves.test {x : Bool} (ha : x = true → Proves n i D E a f) :
    Proves n i D E (testR x a) f := by
  by_cases h : x = true
  · exact (ha h).mono fun _ hw => Means.test fun _ => hw
  exact Eventually.of_forall fun _ => Means.test fun h' => False.elim (h h')

theorem Proves.zero (n i D E) : Proves n i D E blank (fun _ => 0) :=
  Eventually.of_forall fun _ => means_blank

end XY.Square.Dots.SpinForm
