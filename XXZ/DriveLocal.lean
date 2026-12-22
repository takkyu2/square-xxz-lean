module

public import XXZ.DriveLimits

/-!
# Fixed-site differences vanish after energy filtering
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

def px (l : Road (𝒰 : Filter ι) p) (i : Cell) : Ops l := fun n => pauliX (l.loc i n)
def pw (l : Road (𝒰 : Filter ι) p) (i : Cell) : Ops l := fun n => W (l.loc i n)

theorem bx (l : Road (𝒰 : Filter ι) p) (i : Cell) : Bound l (px l i) := by
  refine ⟨2*1,Eventually.of_forall fun _ => ?_⟩
  unfold px
  rw [← site_x]
  exact ax_norm (ladder_op_norm _ _)

theorem bw (l : Road (𝒰 : Filter ι) p) (i : Cell) : Bound l (pw l i) :=
  ⟨1,Eventually.of_forall fun _ => w_le _⟩

theorem bsub (h : Bound l P) (g : Bound l Q) : Bound l (fun i => P i - Q i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,(ha.and hb).mono fun _ hi => (norm_sub_le ..).trans (add_le_add hi.1 hi.2)⟩

theorem bscale (h : Bound l P) (a : ℝ) : Bound l (fun i => a • P i) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨‖a‖*b,hb.mono fun i hi => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)⟩

def quiet (d : Clock l) (P : Ops l) :=
  ∀ α, Flat d α → Tiny l (fun n => d.fast n *ᵥ (P n *ᵥ α n))

theorem quiet_of_zero (d : Clock l) (hp : Bound l P) (hh : ∀ i, (P i).IsHermitian)
    (hz : ∀ α, UnitSoft l α → Tendsto (fun i => Pulse.val (α i) (P i)) 𝒰 (𝓝 0)) :
    quiet d P := by
  have he (α) (h : atRate d α) : Tendsto (fun i => Pulse.val (α i) (P i)) 𝒰 (𝓝 0) := by
    have ht := value_limit hp h.1
    suffices value l P α = 0 by rwa [this] at ht
    rcases value_split hp h.soft with he|⟨β,hb,he⟩
    · exact he
    rw [he,tendsto_nhds_unique (value_limit hp hb.1.small) (hz _ hb),zero_mul]
  intro α h
  obtain ⟨b,hb⟩ := hp
  have ha := project_vanish ⟨b,hb⟩ hh he (stop_rate d h.small)
  have hv := (h.still.map (A₁:=P) hb).map (A₁:=d.fast) (Eventually.of_forall d.fast_norm)
  simpa only [mulVec_sub,sub_sub_cancel] using ha.sub hv

theorem fixed_x (d : Clock l) (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) (i j : Cell) :
    quiet d (fun n => px l i n - px l j n) := by
  apply quiet_of_zero d (bsub (bx l i) (bx l j)) (fun _ => (Aim.herm_x _).sub (Aim.herm_x _))
  intro α h
  have he := (real_limit (Aim.fixed h.1 h.2 ht ha i j)).const_mul 2
  simpa only [px,Pulse.val_sub,← site_x,ax_val,Complex.sub_re,mul_sub,Complex.zero_re,mul_zero] using he

theorem fixed_w (d : Clock l) (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) (i j : Cell) :
    quiet d (fun n => pw l i n - pw l j n) := by
  apply quiet_of_zero d (bsub (bw l i) (bw l j)) (fun _ => (Ray.W_h _).sub (Ray.W_h _))
  intro α h
  have he := (Complex.continuous_im.continuousAt.tendsto.comp (Aim.fixed h.1 h.2 ht ha i j)).const_mul (-2)
  simpa only [pw,Pulse.val_sub,← site_w,ay_val,Function.comp_def,Complex.sub_im,mul_sub,
    Complex.zero_im,mul_zero] using he

end XY.Square.Drive
