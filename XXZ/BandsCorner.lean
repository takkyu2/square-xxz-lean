module

public import XXZ.BandsRadial

/-!
# Positivity of the corner square in the spatial coefficient variables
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

abbrev Moments := ℕ → Cell → ℝ

def moments (hg : Ground t K (2*K) L ψ) (a : ℝ) : Moments := fun n z => mixedCost hg a z n

def expand (M : Moments) (n : ℕ) (x y : ℝ) :=
  ∑ z ∈ disc n, basis z x y * M n z

def corner (M : Moments) (r s : ℝ) :=
  r^2 * expand M 1 1 1 + 2*r*s * expand M 3 1 1 + s^2 * expand M 5 1 1

def Fits (L : ℕ) :=
  Function.Injective (project L ∘ inPatch (disc 1)) ∧
  Function.Injective (project L ∘ inPatch (disc 3)) ∧
  Function.Injective (project L ∘ inPatch (disc 5))

theorem fits_large : ∀ᶠ L in atTop, Fits L := by
  exact (project_eventually_injective (inPatch (disc 1))).and
    ((project_eventually_injective (inPatch (disc 3))).and
      (project_eventually_injective (inPatch (disc 5))))

theorem corner_nonneg (hl : Even (L+3)) (ht : 0 < t) (hL : Fits L)
    (hg : Ground t K (2*K) L ψ) (ha : a ∈ Set.Icc (0:ℝ) 1) (r s : ℝ) :
    0 ≤ corner (moments hg a) r s := by
  obtain ⟨p,hp⟩ := harmonic_corner hl
  have eq (n) (hn : Odd n) (hi : Function.Injective (project L ∘ inPatch (disc n))) :
      expand (moments hg a) n 1 1 = blended hg a p (fun x => x^n) := by
    rw [radial hl ht hg a hn hi]
    simp only [hp,expand,moments]
  let g := (r^2) • (fun x : ℝ => x^1) + (2*r*s) • (fun x : ℝ => x^3) +
    (s^2) • (fun x : ℝ => x^5)
  have hv : ∀ x, 0 ≤ x → 0 ≤ g x := by
    intro x hx
    convert mul_nonneg hx (sq_nonneg (r+s*x^2)) using 1
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h := blended_pos hg ha p hv
  rw [corner,eq 1 (by norm_num) hL.1,eq 3 (by norm_num) hL.2.1,eq 5 (by norm_num) hL.2.2]
  simpa only [g,map_add,map_smul,smul_eq_mul] using h

end XY.Square.Bands
