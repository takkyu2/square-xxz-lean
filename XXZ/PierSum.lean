module

public import XXZ.PierFace

/-!
# An integrated volume and surface budget
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3)
variable (S B : Fin N → Finset (Edge L)) (U : Fin N → Finset (Site L))

def total {X : Type} (S : Fin N → Finset X) : ℕ := ∑ i, (S i).card

def cost (δ a d : ℝ) :=
    volume L + 1 + (6*a^2 + 8*d) * (δ * total S) + 8*(δ * total B) + 2 * total U

def table (Q : Fin N → Site L → ℝ) (H : Fin N → Edge L → ℝ) (i : Fin N) :=
    design ho (S i) (B i) (U i) (Q i) (H i)

omit [NeZero N] in
theorem bill_eq (Q : Fin N → Site L → ℝ) (H : Fin N → Edge L → ℝ) (d a δ : ℝ) :
    bill (1/2) (1+d) δ a S (table ho S B U Q H) = cost S B U δ a d := by
  change volume L +
    (∑ i, (δ * fee (1/2) (1+d) a (S i) (cuts (S i) (B i)) + 2*(U i).card)) + 1 = _
  simp only [charge,cost,total,Nat.cast_sum,mul_add,sum_add_distrib,← Finset.mul_sum]
  ring

theorem measure {d : ℝ} (hs : Sound ho (1/2) (1+d) β a N)
    (hb : ∀ i, RangeOn (S i) a (bonds (Q i))) (hh : ∀ i, RangeOn (S i) a (H i))
    {r : Story L N → ℝ} (hr : ∀ u, Realized ho (table ho S B U Q H) (dt N*β) u (r u)) :
    Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (cost S B U (dt N*β) a d) r := by
  have h := hs S (table ho S B U Q H) (fun i => paid ho _ _ (hb i) (hh i))
    (fun _ => True) r (fun u _ => hr u)
  rw [bill_eq,Ridge.shift] at h
  simpa only [Sleet.Cost,event,ite_true] using h

end XY.Square.Pier
