module

public import XXZ.DikeCount

/-!
# A bounded potential with height proportional to the panel side
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (p : Layout L N) (S : Finset p.Blocks) (n r : ℕ)

def weight (z : Mark L N) := ∑ j : Pulse n r, vertex p S (point p j z)
def voltage (a : ℝ) (z : Mark L N) := a/n * weight p S n r z
def field (a : ℝ) (i : Fin N) (x : Site L) := voltage p S n r a (i,x)

theorem displacement (z w : Mark L N) :
    |weight p S n r z - weight p S n r w| ≤ (switches p n r z w).card := by
  let f (j : Pulse n r) := vertex p S (point p j z) - vertex p S (point p j w)
  have he : ∑ j, f j = ∑ j ∈ switches p n r z w, f j := by
    symm
    refine sum_subset (subset_univ _) fun j _ hj => ?_
    have h : point p j z = point p j w := by simpa [switches] using hj
    simp [f,h]
  rw [weight,weight,← sum_sub_distrib,he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact (sum_le_sum fun j _ => bounded p S (point p j z) (point p j w)).trans_eq
    (by simp)

theorem fixed [NeZero n] (hp : Sleet.Fits p n (8*r)) {b : Bool}
    (hz : label p S (loc p z) = some b) (h : Nearby z z') (a : ℝ) :
    voltage p S n r a z' = if b then a*r else 0 := by
  have he (j : Pulse n r) := anchor p S (corner_at hp j h) hz
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [voltage,weight,he,sum_const,card_univ,nsmul_eq_mul,Pulse,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  split <;> field_simp
  exact mul_zero _

end XY.Square.Dike
