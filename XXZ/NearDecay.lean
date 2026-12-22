module

public import XXZ.NearSpace
public import XXZ.NearRate
public import XXZ.CrossTime

/-!
# Deducing both rates from on-site imaginary-time estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso NormedSpace
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X}

theorem table (hr : Zone t K) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ) :
    ∃ P, Euclidean t K μ ω P := by
  obtain ⟨a,ha,_⟩ := even_series hr.pos hr.bound hw hm
  obtain ⟨P,hp,_⟩ := Time.orbit ha hr
  exact ⟨P,hp⟩

def price (t K μ D : ℝ) := 361+16*magnitude t K μ + 6*D

theorem scale (t K μ : ℝ) (L : ℕ) :
    speed t K μ * ((L+3:ℝ)^3)^3 + (L+3:ℝ)^3 + 1 ≤ (speed t K μ + 2)*(L+3:ℝ)^9 := by
  have hn : (1:ℝ) ≤ L+3 := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  rw [← pow_mul]
  norm_num
  linarith only [pow_le_pow_right₀ hn (by decide : 3 ≤ 9),one_le_pow₀ (n:=9) hn]

theorem space (hr : Zone t K) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ)
    {P : Time.TableFlow} (hp : Euclidean t K μ ω P) (L : ℕ)
    (ht : Real.sqrt (L+3:ℝ) * ‖temporalW P ((L+3:ℝ)^3)‖ ≤ D)
    (x : Cell) (hx : (speed t K μ + 2) * (L+3:ℝ)^9 ≤ ‖x‖) :
    Real.sqrt (L+3:ℝ) * ‖spatialW ω x‖ ≤ price t K μ D := by
  have hn : (1:ℝ) ≤ L+3 := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hv := bridge hr hw hm hp (one_le_pow₀ hn) x ((scale t K μ L).trans hx)
  apply (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans
  have ha := positive t K μ
  have hb : Real.sqrt (L+3:ℝ) ≤ (L+3:ℝ)^3 :=
    (show Real.sqrt (L+3:ℝ) ≤ L+3 by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ L+3 by positivity)]).trans
      (le_self_pow₀ hn (by decide))
  have hc := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (361+16*magnitude t K μ)/(L+3:ℝ)^3 by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at hc
  unfold price
  linarith only [hc,ht]

theorem rates (hr : Zone t K) (hd : 0 ≤ D)
    (ht : ∀ ω, Minimizes t K μ ω → transverse ω = M t K μ →
      ∀ F, Euclidean t K μ ω F → ∀ (L : ℕ) (s : ℝ), (L+3:ℝ)^3 ≤ s →
        Real.sqrt (L+3:ℝ)*‖temporalW F s‖ ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t K μ ω → transverse ω = M t K μ →
      (∀ x, ‖spatialW ω x‖ ≤ C * logEnvelope (1/18) ‖x‖) ∧
      ∀ F, Euclidean t K μ ω F → ∀ s, 0 ≤ s →
        ‖temporalW F s‖ ≤ C * logEnvelope (1/18) s := by
  have hv : 1 ≤ speed t K μ + 2 := by linarith [velocity t K μ]
  have ha := positive t K μ
  have hb : 4 ≤ price t K μ D := by unfold price; linarith
  refine ⟨price t K μ D * factor (speed t K μ + 2),mul_pos (by linarith) (Real.exp_pos _),
    fun ω hw hm => ⟨?_,?_⟩⟩
  · intro x
    obtain ⟨P,hp⟩ := table hr hw hm
    apply envelope hv (norm_nonneg _) (norm_nonneg _)
    · exact (Decay.four (hw.1.1.bound _) (hw.1.1.bound _) (hw.1.1.bound _) (hw.1.1.bound _)).trans hb
    exact fun L => space hr hw hm hp L (ht ω hw hm P hp L _ le_rfl) x
  intro F hf s hs
  apply envelope hv hs (norm_nonneg _)
  · exact (Decay.four (hf.2 _ _ s hs).1 (hf.2 _ _ s hs).1 (hf.2 _ _ s hs).1
      (hf.2 _ _ s hs).1).trans hb
  intro L hl
  apply (ht ω hw hm F hf L s ?_).trans (by unfold price; linarith)
  have hn : (1:ℝ) ≤ L+3 := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  exact (pow_le_pow_right₀ hn (by decide : 3 ≤ 9)).trans
    ((le_mul_of_one_le_left (by positivity) hv).trans hl)

theorem xy_scale (ht : 0 < t) (hp : 0 < M t 0 μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t 0 μ ω → transverse ω = M t 0 μ → ∀ L : ℕ,
      (∀ x : Cell, (64*(2*|t|+|μ|+1)+2)*(L+3:ℝ)^9 ≤ ‖x‖ →
        Real.sqrt (L+3:ℝ)*‖spatialW ω x‖ ≤ C) ∧
      ∀ F, Euclidean t 0 μ ω F → ∀ s : ℝ, (L+3:ℝ)^3 ≤ s → Real.sqrt (L+3:ℝ)*‖temporalW F s‖ ≤ C := by
  have hq := PairDrive.constant ht hp
  have hb : PairDrive.prefactor t μ ≤ price t 0 μ (PairDrive.prefactor t μ) := by
    unfold price
    linarith [positive t 0 μ]
  refine ⟨_,lt_of_lt_of_le (by linarith : 0 < PairDrive.prefactor t μ) hb,fun ω hw hm L => ⟨?_,?_⟩⟩
  · obtain ⟨P,hf⟩ := table (PairDrive.zone ht) hw hm
    simpa only [speed,magnitude,abs_zero,add_zero] using space (PairDrive.zone ht) hw hm hf L
      (PairDrive.time ht hp hw hm hf L le_rfl)
  exact fun _ hf _ hs => (PairDrive.time ht hp hw hm hf L hs).trans hb

end XY.Square.Near
