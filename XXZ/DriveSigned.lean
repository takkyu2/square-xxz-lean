module

public import XXZ.DriveUnder

/-!
# Encoding squares of real and imaginary local differences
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

omit [Fintype X] in
theorem scaled_h (ha : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [← Complex.coe_smul]
  exact herm_scaled ha _

theorem scaled_mass (ha : 0 ≤ a) (A : Op X) (v : Wave X) :
    mass ((√a • A) *ᵥ v) = a * mass (A *ᵥ v) := by
  rw [← Complex.coe_smul,smul_mulVec,mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt ha]

theorem scaled_tiny (h : Tiny l (fun i => d.fast i *ᵥ (P i *ᵥ α i))) (r : ℝ) :
    Tiny l (fun i => d.fast i *ᵥ ((r • P i) *ᵥ α i)) := by
  simpa only [← Complex.coe_smul,smul_mulVec,mulVec_smul] using h.smul (r:ℂ)

theorem under_plus (ha : 0 ≤ a) (hp : Bound l P) (hh : ∀ i, (P i).IsHermitian)
    (hq : ∀ i, Active (P i))
    (ht : ∀ α, Clear d α → Tiny l (fun i => d.fast i *ᵥ (P i *ᵥ α i))) :
    Under d (fun i v => a * mass (P i *ᵥ v)) := by
  have hb := bscale hp √a
  refine ⟨_,leak_code d hb (fun i => scaled_h (hh i) _) (fun i => (hq i).scale _),?_,?_⟩
  · intro i v
    exact (leak_le ..).trans_eq (scaled_mass ha _ _)
  intro α h
  have he := (filtered_loss hb h.1 (scaled_tiny (ht _ h) _)).neg
  rw [neg_zero] at he
  exact he.congr fun i => by rw [Band.leak,scaled_mass ha]; ring

theorem under_minus (ha : 0 ≤ a) (hp : Bound l P) (hh : ∀ i, (P i).IsHermitian)
    (hq : ∀ i, Active (Complex.I • P i)) (ht : quiet d P) :
    Under d (fun i v => -a * mass (P i *ᵥ v)) := by
  have hb := bscale hp √a
  apply under_code
  refine (neg_leak_code d hb (fun i => scaled_h (hh i) _) (fun i => ?_)).change ?_
  · rw [smul_comm]
    exact (hq i).scale _
  intro α h
  have he := filtered_loss hb h (scaled_tiny (ht _ h) _)
  exact he.congr fun i => by rw [Band.leak,scaled_mass ha]; ring

end XY.Square.Drive
