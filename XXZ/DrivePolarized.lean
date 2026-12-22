module

public import XXZ.DriveTurn

/-!
# Every vector on the supporting face has zero real transverse field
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

def xField (l : Road (𝒰 : Filter ι) p) : Ops l := fun _ => pauliX 0
def wField (l : Road (𝒰 : Filter ι) p) : Ops l := fun _ => W 0

theorem x_bound (l : Road (𝒰 : Filter ι) p) : Bound l (xField l) := by
  rw [show xField l = px l 0 by funext i; simp [xField,px,Road.loc]]
  exact bx l 0

theorem w_bound (l : Road (𝒰 : Filter ι) p) : Bound l (wField l) :=
  ⟨1,Eventually.of_forall fun _ => w_le _⟩

theorem turn_line {x w : ℝ} (h : ∀ t : ℝ, (w+t*x)/Sources.stretch t ≤ w) : x = 0 := by
  have hz : x/2 = 0 := by
    apply at_top_line (neg_nonpos.mpr (abs_nonneg w))
    intro t
    have hl : 0 ≤ Sources.stretch t - 1 := by
      nlinarith [Sources.stretch_sq t,Sources.stretch_pos t,sq_nonneg t]
    have ht := mul_le_mul_of_nonneg_left (le_abs_self w) hl
    have hh := mul_le_mul_of_nonneg_right (turn_bound t) (abs_nonneg w)
    linarith only [(div_le_iff₀ (Sources.stretch_pos t)).mp (h t),ht,hh]
  linarith

theorem polarized (ha : 0 < a) (h : Face l (centered l (score l R a b) c))
    (hu : Mild l α) (hz : value l (centered l (score l R a b) c) α = 0) :
    value l (xField l) α = 0 := by
  apply turn_line (w:=value l (wField l) α)
  intro t
  have hv := turn_mild t hu
  have hd := (value_limit h.bound hv.small).sub (value_limit h.bound hu.small)
  have hw := value_limit (w_bound l) hu.small
  have hx := value_limit (x_bound l) hu.small
  have he := ((((hw.add (hx.const_mul t)).div_const (Sources.stretch t)).sub hw).const_mul a)
  have heq := tendsto_nhds_unique_of_eventuallyEq hd he (by
    filter_upwards with i
    simp only [centered,score,Pulse.val_sub,Pulse.val_scale,Pulse.val_one,Sources.orient_mass,turn_quad,
      turn_w,xField,wField]
    ring)
  rw [hz,sub_zero] at heq
  have hh := h.upper _ hv
  rw [heq] at hh
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh ha)

theorem face_cross (ha : 0 < a) (h : Face l (centered l (score l R a b) c))
    (hu : Mild l α) (hz : value l (centered l (score l R a b) c) α = 0)
    (hn : Scope l N) :
    Tendsto (fun i => (br (tx l N i *ᵥ α i) (pauliX 0 *ᵥ α i)).re) 𝒰 (𝓝 0) := by
  have hv := tx_mild hn hu
  have he := h.tx hu hz hn (score_comm hn R a b c)
  have ht' (v) (g : Mild l v) (e : value l (centered l (score l R a b) c) v = 0) :
      Tendsto (fun i => Pulse.val (v i) (pauliX 0)) 𝒰 (𝓝 0) := by
    have hh := value_limit (x_bound l) g.small
    rw [polarized ha h g e] at hh
    exact hh
  have hr := (((ht' _ (hu.add hv) (h.add hu hz hv he)).sub (ht' _ hu hz)).sub (ht' _ hv he)).div_const 2
  simpa only [sub_zero,zero_div,Band.real_polar (Aim.herm_x _),
    mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] using hr

end XY.Square.Drive
