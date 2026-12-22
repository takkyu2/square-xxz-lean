module

public import XXZ.DriveBend

/-!
# From nearest-neighbour hopping to arbitrary chords in a fixed square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem joined_step (d : Clock l) (hp : |p.2.1| < 2*p.1) (i : Cell) (o : Bool) :
    Joined d i (i+step o) := by
  intro a ha
  have he := (code_const d (4*a)).add (code_cut d hp (show 0 ≤ 4*a by positivity) (l.loc i) o)
  apply under_code
  apply he.eq
  filter_upwards with n v
  rw [Road.loc,Road.loc,project_add,chord_link (neighbor_ne _ _ _)]
  ring

theorem joined_path (d : Clock l) (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1)
    (i : Cell) (o : Bool) (m : ℕ) : Joined d i (i+m • step o) := by
  have ha := Selection.plane_agreement ht hp p.2.2
  induction m with
  | zero =>
    rw [zero_smul,add_zero]
    have h := joined_step d hp i o
    exact h.trans h.symm ht ha
  | succ m ih =>
    rw [succ_nsmul,← add_assoc]
    exact ih.trans (joined_step d hp _ _) ht ha

theorem joined_site (d : Clock l) (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1)
    (x : Site R) : Joined d 0 (liftSite R x) := by
  have he : x.1.val • step false + x.2.val • step true = liftSite R x := by
    ext <;> simp [step,liftSite]
  rw [← he]
  have h := joined_path d ht hp 0 false x.1.val
  rw [zero_add] at h
  exact h.trans (joined_path d ht hp _ _ _) ht (Selection.plane_agreement ht hp _)

theorem joined_square (d : Clock l) (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1)
    (x y : Site R) : Joined d (liftSite R x) (liftSite R y) :=
  (joined_site d ht hp x).symm.trans (joined_site d ht hp y) ht (Selection.plane_agreement ht hp _)

end XY.Square.Drive
