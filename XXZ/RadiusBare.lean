module

public import XXZ.MeshAxis

/-!
# Removing the auxiliary uniform source before rescaling a pair
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}

def bare (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) :=
  Pin.gen p L + (s:ℂ) • profile P X Y 1

def rate (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) :=
  Pin.peak (bare p s P X Y) / s

theorem bare_herm (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) :
    (bare p s P X Y).IsHermitian := by
  have hh : (Pin.gen p L).IsHermitian :=
    (hamiltonian_hermitian ..).neg.add (by simp [IsHermitian])
  apply hh.add
  apply Pin.herm_scaled
  simpa only [Complex.ofReal_one] using profile_herm P X Y 1

theorem peak_gap (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Pin.peak A - Pin.peak B ≤ ‖A-B‖ := by
  obtain ⟨v,hv,he⟩ := (Pin.peak_spec ha).2
  linarith only [he,(Pin.peak_spec hb).1 v hv,Sources.ev_le v hv A B]

theorem rate_gap (p : Parameters) (hs : 0 < s) (P : κ → Site L) (X Y : κ → ℝ) :
    |rate p s P X Y - Sources.score p s P X Y| ≤ s*2 := by
  have h₁ := peak_gap (bare_herm p s P X Y) (gen_herm p s P X Y)
  rw [norm_sub_rev] at h₁
  have h₂ := peak_gap (gen_herm p s P X Y) (bare_herm p s P X Y)
  have he : ‖Sources.generator p s P X Y - bare p s P X Y‖ ≤ s*2*s := by
    rw [Sources.generator,Sources.drive,bare,add_sub_add_left_eq_sub,← smul_sub,
      add_sub_cancel_right,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    linarith only [mul_le_mul_of_nonneg_left (background_norm L) (sq_nonneg s)]
  rw [rate,Sources.score,← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_le]
  constructor <;> linarith only [h₁,h₂,he]

theorem rate_limit (d : Regime U p) (hm : 0 < magnetization p) (J : Marks d κ) (X Y : κ → ℝ) :
    Tendsto (fun i => rate (d.road.z i) (d.s i) (J i) X Y) U
      (𝓝 (Sources.price d J X Y * magnetization p)) := by
  have hh := d.zero.mul_const 2
  rw [zero_mul] at hh
  have ht := price_eq d J X Y hm
  have hl := ht.sub hh
  have hu := ht.add hh
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [d.pos] with i hi
    rw [billAt]
    linarith only [(abs_le.mp (rate_gap (d.road.z i) hi (J i) X Y)).1]
  filter_upwards [d.pos] with i hi
  rw [billAt]
  linarith only [(abs_le.mp (rate_gap (d.road.z i) hi (J i) X Y)).2]

end XY.Square.Radius
