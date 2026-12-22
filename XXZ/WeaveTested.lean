module

public import XXZ.WeaveErrors

/-!
# Finite intersections of scale tests before either physical limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile
open Pulse.Iso

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}
variable {y₀ : Site L}
variable {K μ E δ η : ℝ}

theorem tests (hp : p ∈ Drive.regular) (hr : 0 < r) (hu : r ≤ 1) (M J : ℕ) :
    ∀ᶠ z in atTop, ∀ᶠ q in 𝓝 p, Zone q.1 q.2.1 → ∀ᶠ L in atTop,
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 c E L ψ →
        Tests ψ (Cloud.level p) r M J z := by
  obtain ⟨⟨ht,hk⟩,hm⟩ := hp
  have ha : 0 < Cloud.level p := by unfold Cloud.level; positivity
  obtain ⟨z₀,hz⟩ := eventually_atTop.1 (Deletion.scales ht hk ha hr hu (caliber M J))
  filter_upwards [eventually_ge_atTop z₀] with z h
  let S := Finset.Icc z (z*2^(z^10))
  have h₁ := (eventually_all_finset S).mpr fun u hu => hz u (h.trans (mem_Icc.mp hu).1)
  filter_upwards [h₁] with q hq hh
  filter_upwards [(eventually_all_finset S).mpr fun u hu => hq u hu hh] with L hL
  filter_upwards [(eventually_all_finset S).mpr hL] with c hc
  intro E ψ hg u hx hy
  exact sample (hc u (mem_Icc.mpr ⟨hx,hy⟩)) hg

def setRate (a : ℝ) := min 1 (a/2^65)

theorem rate_good (ha : 0 < a) :
    0 < setRate a ∧ setRate a ≤ 1 ∧ 2*setRate a ≤ a ∧ 2*setRate a/a ≤ down 64 := by
  have hu : setRate a ≤ a/2^65 := min_le_right ..
  refine ⟨lt_min one_pos (by positivity),min_le_left ..,?_,?_⟩
  · linarith
  rw [div_le_iff₀ ha,down]
  linarith

def clockwork := 3^16
def divisor := 1024

theorem admissible (hp : 0 < p.1) (ha : 0 < a) :
    ∀ᶠ z in atTop, Large z ∧ Adjusted a (setRate a) (multi z) (clip z) clockwork divisor z ∧
      ∀ᶠ q in 𝓝 p, 0 < q.1 → ∀ (L : ℕ) {c E : ℝ} {ψ : Wave (Site L)}, 0 < c → c ≤ 1 →
        FieldGround q.1 q.2.1 q.2.2 c E L ψ → Control ψ (multi z) (baseError z) := by
  obtain ⟨hr,-,hu,-⟩ := rate_good ha
  filter_upwards [large,adjusted hr hu (M:=clockwork) (J:=divisor) le_rfl le_rfl,
    control_eventual (expense p+1)] with z hz he hc
  exact ⟨hz,he,(expenses hp).mono fun q hq hq' => hc q hq' hq⟩

end XY.Square.Weave
