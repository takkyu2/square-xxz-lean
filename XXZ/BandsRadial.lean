module

public import XXZ.BandsInverse

/-!
# Exact orbit expansion of the odd dispersion polynomials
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

theorem sum_disc_vertical (n : ℕ) (F : Cell → ℝ) :
    ∑ z ∈ disc n, F (z.1,-z.2) = ∑ z ∈ disc n, F z := by
  let u := Dots.flipY
  have hi : Function.Involutive u := by intro x; simp [u,Dots.flipY]
  have he (x : Cell) : u x ∈ disc n ↔ x ∈ disc n := by simp [mem_disc,SwapTail.count,u,Dots.flipY]
  exact sum_bij' (fun z _ => u z) (fun z _ => u z) (fun z => (he z).mpr)
    (fun z => (he z).mpr) (fun z _ => hi z) (fun z _ => hi z) (fun _ _ => rfl)

theorem sum_disc_diag (n : ℕ) (F : Cell → ℝ) :
    ∑ z ∈ disc n, F (z.2,z.1) = ∑ z ∈ disc n, F z := by
  let u := Dots.diag
  have hi : Function.Involutive u := fun _ => rfl
  have he (x : Cell) : u x ∈ disc n ↔ x ∈ disc n := by
    simp [mem_disc,SwapTail.count,u,Dots.diag,add_comm]
  exact sum_bij' (fun z _ => u z) (fun z _ => u z) (fun z => (he z).mpr)
    (fun z => (he z).mpr) (fun z _ => hi z) (fun z _ => hi z) (fun _ _ => rfl)

theorem expand_disc (n : ℕ) (p : Site L) {F : Cell → ℝ} (h : SquareSym F) :
    ∑ z ∈ disc n, harmonicAt p z * F z =
      ∑ z ∈ disc n, (tone p (project L z)).re * F z := by
  let g (z : Cell) := (tone p (project L z)).re * F z
  have he (z : Cell) : harmonicAt p z * F z =
      (g z + g (z.1,-z.2) + g (z.2,z.1) + g (z.2,-z.1))/4 := by
    rcases z with ⟨i,j⟩
    simp only [g,harmonic_expand,h.flip,h.swap i j]
    ring
  simp only [he,← sum_div,sum_add_distrib]
  rw [sum_disc_vertical n g,sum_disc_diag n g,sum_disc_diag n (fun z => g (z.1,-z.2)),
    sum_disc_vertical n g]
  unfold g
  ring

theorem radial (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (a : ℝ) (ho : Odd n) (hi : Function.Injective (project L ∘ inPatch (disc n)))
    (p : Site L) :
    blended hg a p (fun e => e^n) =
      ∑ x ∈ disc n, harmonicAt p x * mixedCost hg a x n := by
  rw [blended_expansion hl ht hg a ho hi]
  exact (expand_disc n p (spatial_sym hl ht hg (power n) a)).symm

theorem harmonic_corner (hl : Even (L+3)) :
    ∃ p : Site L, ∀ z : Cell, harmonicAt p z = basis z 1 1 := by
  obtain ⟨k,hk⟩ := hl
  have he : rawCoord (k : Coord L) = 1 := by
    have hlt : k < L+3 := by omega
    rw [rawCoord,ZMod.val_natCast,Nat.mod_eq_of_lt hlt,div_eq_iff (by positivity),one_mul]
    exact_mod_cast (show 2*k = L+3 by omega)
  exact ⟨(k,k),fun z => by simp [harmonicAt,he]⟩

end XY.Square.Bands
