module

public import XXZ.WeaveJoin

/-!
# The joint exception bound and the deterministic path cost at fixed observation size
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}
variable {y₀ : Site L}
variable {K μ E δ η : ℝ}

def miss (a r : ℝ) (z : ℕ) :=
  risk a r (sideN z) (spanN z) (z^7) (z^10) (z^6) + riskBig a r (sideN z) (z^10)
def fault (δ D η : ℝ) (z : ℕ) (u : ℕ) :=
  (u:ℝ)^3*(D⁻¹^2*(stepsCost δ z*η))
def pit (a r δ D η : ℝ) (J z u v : ℕ) :=
  fault δ D η z u + miss a r z + (v:ℝ)*((ratio J z)^2*(stepsCost δ z*η))
def fare (δ : ℝ) (J z : ℕ) :=
  (legs z:ℝ)*((ratio J z)^2*stepsCost δ z)*(4*jumps z+1:ℝ)^4

abbrev area (L z : ℕ) := Tile.patch L (extent z)
abbrev moves (L z : ℕ) := arcs (jumps z) (area L z)

theorem connect (ha : Adjusted a r δ D M J z) (hc : Control ψ δ η)
    (hg : Upper.Law (modulus ψ)) (hn : ∀ τ, ψ τ ≠ 0) (ht : Tests ψ a r M J z)
    (hL : extent z ≤ L) (hj : j ∈ area L z) (he : y₀ ∈ area L z) :
    Sure ψ (fault δ D η z (area L z).card + miss a r z)
      (Reaches ψ (ratio J z) (moves L z) (legs z) j y₀) := by
  have hz : 0 < z := by have := ha.high; omega
  have hm : 0 < spanN z := pow_pos hz _
  have hl : 0 < fineN z := pow_pos hz _
  obtain ⟨x,i,hx,hi,hj'⟩ := tiles_cover hm hl hj
  obtain ⟨y,l,hy,hl',he'⟩ := tiles_cover hm hl he
  have hp := board (m:=spanN z) (ℓ:=fineN z) (N:=sideN z) hL
  have hM : 0 < M := by have := ha.scale; omega
  have hs := hp.base ha.high ht hx hy
  have hb := hp.big le_rfl hM ha.large ha.high ht ha.gap ha.rate
  have hv := tame hc ha.floor j (area L z) (jumps z)
  apply (hv.mix (hs.mix hb)).mono le_rfl
  rintro σ ⟨h₁,h₂,h₃⟩ h₀
  have h : Scene ψ j (area L z) D (localCost δ z) (jumps z) σ :=
    ⟨hg,hn,h₀,hj,ha.floor,ha.cap,one_le_pow₀ hc.ample,h₁⟩
  exact hp.join h ha hx hy hi hl' hj' he' h₂ h₃ h₀

theorem passage (ha : Adjusted a r δ D M J z) (hc : Control ψ δ η)
    (hg : Upper.Law (modulus ψ)) (hn : ∀ τ, ψ τ ≠ 0) (ht : Tests ψ a r M J z)
    (hL : extent z ≤ L) (hj : j ∈ area L z) (he : y₀ ∈ area L z) :
    OneWay ψ (ratio J z * localCost δ z)
      (pit a r δ D η J z (area L z).card (moves L z).card) (fare δ J z) j y₀ := by
  have hs := connect ha hc hg hn ht hL hj he
  exact pass (r:=stepsCost δ z) (zero_le_one.trans (ratio_ge J z))
    (by unfold stepsCost; positivity)
    (one_le_mul_of_one_le_of_one_le (ratio_ge J z) (one_le_pow₀ hc.ample))
    (incident_overlap (jumps z) (area L z)) (local_step hc) hs

theorem current_bound (ha : Adjusted a r δ D M J z) (hc : Control ψ δ η)
    (hg : FieldGround t K μ c E L ψ) (hz : Pulse.Iso.Zone t K) (hh : 0 < c) (ht : Tests ψ a r M J z)
    (hL : extent z ≤ L) (hj : j ∈ area L z) (he : y₀ ∈ area L z)
    {v : Wave (Site L)} (hv : mass v ≤ 1) :
    let R := fare δ J z
    let B := pit a r δ D η J z (area L z).card (moves L z).card
    ‖br v (SwapTail.current j y₀ *ᵥ ψ)‖ ≤
      2*√((R+R) * (2*(ev v (gapOp t K μ c E L)).re/t)) + 2*√(B+B) := by
  have hu := Upper.source_law hz.pos.le hz.bound hh (hg.modulus hz.pos.le hh.le)
  have hn := Upper.everywhere hz.pos.le hh hg
  have h₁ := passage ha hc hu hn ht hL hj he
  have h₂ := passage ha hc hu hn ht hL he hj
  have hs := h₁.safe h₂ (one_le_mul_of_one_le_of_one_le (ratio_ge J z) (one_le_pow₀ hc.ample))
  exact absolute hz.pos hh hg hv (by unfold fare stepsCost; positivity) hs

end XY.Square.Weave
