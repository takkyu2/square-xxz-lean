module

public import XXZ.FerryPaid

/-!
# From local costs along strands to a bound on the entire record
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {F K : Mark L N → ℝ} {l : ℕ}
def Local (n B : ℕ) (ho : 2 ∣ L+3) (δ : ℝ) (u : Story L N)
    (F K : Mark L N → ℝ) :=
  ∀ z, F z ≠ 0 → 2*δ ≤ K z ∨
    (∀ i, Tide.box n B (drift ho u z i) → F (visit ho u z i) = F z) ∧
    (∀ l, Run n B ho u z l → 8*(B:ℝ) ≤ value ho u z l K)

theorem cover (hw : Wide L N n B) (hn : 0 < n) (hb : 0 < B) (hd : 0 ≤ δ)
    (ht : (n:ℝ)*δ ≤ 2) (hk : ∀ z, 0 ≤ K z) (hf : ∀ z, |F z| ≤ 2)
    (h : Local n B ho δ u F K) :
    ∑ z, dur ho z δ * F z ≤ ∑ z, K z := by
  rw [← sub_nonpos,← sum_sub_distrib]
  apply balance (σ:=Coil.forward ho u) (f:=debt ho δ F K)
  intro z
  by_cases he : F z = 0
  · exact now ho hd (hk z) (hf z) (.inl he)
  rcases h z he with hh|⟨hh,hv⟩
  · exact now ho hd (hk z) (hf z) (.inr hh)
  exact later hw hn hb hd ht hk (hf z) hh hv

end XY.Square.Ferry
