module

public import XXZ.DrivePath
public import XXZ.DriveSum

/-!
# A lower test for squared window magnetization from a finite pulse train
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

def length (l : Road (𝒰 : Filter ι) p) (R : ℕ) : ProbeValue l :=
  fun n v => size (wide (l.L n) R false) v

theorem under_window (d : Clock l) (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1) (R : ℕ) :
    Under d (fun n v => -length l R n v) := by
  let G : Site R → Site R → ProbeValue l := fun x y n v =>
    ((volume R)⁻¹^2 / 2) * chord (windowMap (l.L n) R x) (windowMap (l.L n) R y) v
  have h (x y : Site R) : Under d (G x y) :=
    joined_square d ht hp x y _ (by positivity)
  have hh := under_sum univ (fun x n v => ∑ y, G x y n v)
    (fun x => under_sum univ (G x) (h x))
  exact (hh.add (under_code (code_const d (-2)))).eq fun _ v => square_chords R v

end XY.Square.Drive
