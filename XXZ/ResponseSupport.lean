module

public import XXZ.ResponseCold
public import XXZ.ResponseBudget

/-!
# Support inequalities and two axes of the holomorphic continuation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}
open Perron Tether
variable {M N R : Rop L} {v w₁ : SwapTail.Test (Site L)} {p : Parameters}
variable {H D₁ : Op (Site L)}

theorem cold_norm (ha : A.IsHermitian) (B : Op X)
    (h : ∀ v, mass v = 1 → (ev v A).re = Pin.peak A → ‖ev v B‖ ≤ a) :
    ‖cold ha B‖ ≤ a := by
  rw [cold_apply]
  refine (norm_sum_le ..).trans (le_trans (b:=∑ i, share ha i * a) ?_ ?_)
  · apply sum_le_sum
    intro i _
    by_cases hi : share ha i = 0
    · simp [hi]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (share_nn _ _)]
    exact mul_le_mul_of_nonneg_left (h _ (mode_unit ha i) (share_peak ha hi)) (share_nn _ _)
  rw [← sum_mul,share_total,one_mul]

theorem cold_le (ha : A.IsHermitian) (B : Op X)
    (h : ∀ v, mass v = 1 → (ev v A).re = Pin.peak A → (ev v B).re ≤ a) :
    (cold ha B).re ≤ a := by
  rw [cold_apply,Complex.re_sum]
  refine le_trans (b:=∑ i, share ha i * a) (sum_le_sum fun i _ => ?_) ?_
  · by_cases hi : share ha i = 0
    · simp [hi]
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (h _ (mode_unit ha i) (share_peak ha hi)) (share_nn _ _)
  rw [← sum_mul,share_total,one_mul]

theorem cold_val (ha : A.IsHermitian) : (cold ha A).re = Pin.peak A := by
  apply le_antisymm (cold_le ha _ fun _ _ hv => hv.le)
  have h := cold_le ha (-A) (a:=-Pin.peak A) fun v _ hv => by
    rw [← neg_one_smul ℂ,ev_smul,neg_one_mul,Complex.neg_re,hv]
  rwa [map_neg,Complex.neg_re,neg_le_neg_iff] at h

theorem cold_peak (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (cold ha B).re ≤ Pin.peak B := cold_le ha _ fun _ hv _ => (peak_spec hb).1 _ hv

open Ribbon

theorem Tube.smooth (h : Tube H D₁) (i : Site L) (b : Bool) :
    ∃ G, Smooth 10 G ∧
      (∀ x : ℝ, (x:ℂ) ∈ small → G x = cold (herm h.hermA h.hermB x) (ladder i b)) ∧
      (∀ z ∈ small, ∀ M : Rop L, beam H D₁ z = embed M → ∀ x v w, Leader M x v w →
        G z = (Perron.avg v w (atom i b):ℂ)) := by
  choose Q hQ hR using h.samples i b
  obtain ⟨u,G,hu,hG,ht⟩ := compact (l:=atTop) (Eventually.of_forall hQ)
  refine ⟨G,hG,?_,?_⟩
  · intro x hx
    apply tendsto_nhds_unique (ht _ hx)
    refine ((cold_limit (herm h.hermA h.hermB x) (ladder i b)).mono_left hu).congr ?_
    intro n
    exact (hR n _ hx (by rw [exp_power]; exact trace_exp (herm_scaled
      (herm h.hermA h.hermB x) n))).symm
  intro z hz M he x v w hr
  apply tendsto_nhds_unique (ht _ hz)
  refine ((hr.traces (atom i b)).mono_left hu).congr' ?_
  filter_upwards [(leader_trace hr).filter_mono hu] with n hn
  rw [hR n _ hz (by rwa [he]),he,embed_atom]

end XY.Square.Response
