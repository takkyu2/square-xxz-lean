module

public import XXZ.BandsReduce

/-!
# Small dyadic interval witnesses for two resolutions of the cosine grid
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def frac (x : ℤ) := (x:ℝ)/precision

theorem Hull.fits.error {s : Hull} (hs : s.fits x) (hc : closeHull s) :
    |x-frac s.lo| ≤ 1/10^27 := by
  have hh : (s.hi:ℝ)-s.lo ≤ 2^20 := by unfold closeHull at hc; exact_mod_cast hc
  obtain ⟨h₁,h₂⟩ := hs
  unfold frac
  norm_num [precision] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [hh,h₁,h₂]

def narrow (n r : ℕ) := ∀ j, j ≤ r → closeHull (enclosure n j)

theorem narrow_grid {r : ℕ} (hn : n ≤ 28) (hr : n ≤ 10 ∨ r ≤ 400) : narrow n r := by
  intro j hj
  have he : reduceAngle (2^n) j ≤ lastAngle n := by
    rw [lastAngle]
    split
    · exact (reduce_fit _ _ (by positivity)).1
    have hu := Nat.mod_le j (2*2^n)
    dsimp only [reduceAngle]
    split <;> omega
  dsimp only [enclosure]
  rw [ite_eq_left ⟨hn,he⟩]
  exact (Seeds.certified n hn _ he).2

def knotInt (n I k : ℕ) (i : Tap) := (enclosure (n+2) (k*(I*4+i.val))).lo
def markInt (n I k : ℕ) (i : Mark) := (enclosure (n+4) (k*(I*16+i.val))).lo

theorem knot_close {k : ℕ} (h : narrow (n+2) (k*(I+1)*4)) (i : Tap) :
    |harm k (stretch (2^n) I (knot i)) - frac (knotInt n I k i)| ≤ 1/10^27 := by
  apply (knot_angle n I k i).error
  rw [mul_assoc] at h
  exact h _ (Nat.mul_le_mul_left _ (by have := i.isLt; omega))

theorem mark_close {k : ℕ} (h : narrow (n+4) (k*(I+1)*16)) (j : Mark) :
    |harm k (stretch (2^n) I (mark j)) - frac (markInt n I k j)| ≤ 1/10^27 := by
  apply (mark_angle n I k j).error
  rw [mul_assoc] at h
  exact h _ (Nat.mul_le_mul_left _ (by have := j.isLt; omega))

end XY.Square.Bands
