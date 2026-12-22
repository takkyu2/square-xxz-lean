module

public import XXZ.HeightMove
public import XXZ.SwapBall

/-!
# Short transpositions after relocating the anchor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}
variable {j x y z : Site L} {σ τ : Config (Site L)} {t₀ K μ h E : ℝ}
variable {F G R T : Finset (Site L)} {m ℓ : ℕ} {D : ℝ}

def Tame (ψ : Wave (Site L)) (j : Site L) (T : Finset (Site L)) (D c : ℝ) (n : ℕ)
    (σ : Config (Site L)) :=
  ∀ x ∈ T, ∀ z ∈ T, ∀ y ∈ T, Close n z y →
    ‖ψ (SwapTail.turn z y (lift j x σ))‖ ≤ max (D*‖ψ σ‖) (c*‖ψ (lift j x σ)‖)

theorem tame_one (hc : Control ψ a b) (hD : 0 < D) (j x : Site L) (he : Close n z y) :
    Sure ψ (D⁻¹^2*((4*a^2)^(2*n)*b)) (fun σ =>
      ‖ψ (SwapTail.turn z y (lift j x σ))‖ ≤
        max (D*‖ψ σ‖) (a^(2*n)*‖ψ (lift j x σ)‖)) := by
  obtain ⟨m,hm,hn⟩ := around_walk he.symm
  have hs := (hm.safe hc hn).sure.carry ((lift j x).trans (SwapTail.turn z y)) (inv_nonneg.mpr hD.le)
  apply hs.mono le_rfl
  intro σ hσ
  rw [le_max_iff]
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hr := hσ ((le_inv_mul_iff₀ hD).mpr (not_le.mp h).le)
  have ha (τ) : SwapTail.turn z y (SwapTail.turn z y τ) = τ := by
    ext t
    simp [SwapTail.turn_apply]
  simpa only [Equiv.trans_apply,ha] using hr

theorem tame (hc : Control ψ a b) (hD : 0 < D) (j : Site L) (T : Finset (Site L)) (n : ℕ) :
    Sure ψ ((T.card:ℝ)^3*(D⁻¹^2*((4*a^2)^(2*n)*b))) (Tame ψ j T D (a^(2*n)) n) := by
  have h₀ := hc.nonneg
  let P := fun (x z y : Site L) (σ : Config (Site L)) => Close n z y →
    ‖ψ (SwapTail.turn z y (lift j x σ))‖ ≤ max (D*‖ψ σ‖) (a^(2*n)*‖ψ (lift j x σ)‖)
  have h (x z y) : Sure ψ (D⁻¹^2*((4*a^2)^(2*n)*b)) (P x z y) := by
    by_cases he : Close n z y
    · exact (tame_one hc hD j x he).mono le_rfl fun _ h _ => h
    exact (Sure.valid ψ (P:=P x z y) fun _ e => (he e).elim).mono (by positivity) fun _ h => h
  rw [show (T.card:ℝ)^3 = T.card*(T.card*(T.card:ℝ)) by ring,mul_assoc,mul_assoc]
  exact Sure.bunch T _ fun x _ => Sure.bunch T _ fun z _ => Sure.bunch T _ fun y _ => h x z y

end XY.Square.Height
