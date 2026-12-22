module

public import XXZ.DotsPressure

/-!
# Neutral hopping sign for arbitrary complex ground vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

variable {K μ : ℝ}

theorem perron (ht : 0 < t) (hg : Ground t K μ L ψ)
    (σ : Config (Site L)) (e : Equiv.Perm (Site L)) :
    0 ≤ (conj (ψ σ) * ψ (σ ∘ e)).re := by
  by_cases he : ψ σ = 0
  · simp [he]
  have hv := hg.eigen.combo (hg.modulus_eigen ht hg.eigen) (XY.modulus ψ σ) (ψ σ)
  have hp : e ∈ preserveZero _ := swaps_generate _ (hg.zero_hop ht hv) _
  have hr := hp σ (by simp [mul_comm])
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero,XY.modulus] at hr
  apply nonneg_of_mul_nonneg_right _ (norm_pos_iff.mpr he)
  rw [← Complex.re_ofReal_mul,mul_left_comm,hr,← mul_assoc,Complex.conj_mul']
  rw [Complex.re_mul_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  positivity

theorem hop_pos (ht : 0 < t) (hg : Ground t K μ L ψ) (hne : i ≠ j) :
    0 ≤ (ev ψ (hop i j)).re := by
  rw [ev,Complex.re_sum]
  refine Finset.sum_nonneg fun σ _ => ?_
  rw [hop_action hne]
  split
  · exact perron ht hg _ _
  simp

theorem transverse (hne : i ≠ j) :
    sx i * sx j - sy i * sy j = (2:ℂ) • (hop i j + hop j i) := by
  rw [sx,sx,sy,sy,hop,hop,ladder_commute hne.symm true false]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,two_smul]
  abel

theorem point_ineq (ht : 0 < t) (hg : Ground t K μ L ψ)
    (hc : color L i * color L j = -1) :
    (ev ψ (pair i j)).re ≤ (ev ψ (spin i .z * spin j .z)).re := by
  have hn : i ≠ j := by
    rintro rfl
    rw [color_unit] at hc
    norm_num at hc
  have hv := add_nonneg (hop_pos ht hg hn) (hop_pos ht hg hn.symm)
  rw [formula,← Complex.ofReal_mul,hc,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,
    transverse hn,two_smul,ev_add,ev_neg,ev_add,ev_add,Complex.add_re,Complex.neg_re,
    Complex.add_re,Complex.add_re,spin,spin]
  linarith

def Permutes (U : Op (Site L)) := IsGate U ∧ ∀ i j, act U (pair i j) = pair i j

theorem lift_ground {U : Op (Site L)} (hg : Ground t (2*t) (2*(2*t)) L ψ)
    (hl : Even (L+3)) (hu : Permutes U) : Ground t (2*t) (2*(2*t)) L (U *ᵥ ψ) := by
  have he : act U (hamiltonian t (2*t) (2*(2*t)) L) =
      hamiltonian t (2*t) (2*(2*t)) L := by
    simp only [Instrument.box_eq,act_sum,Instrument.indexed,bond hl,act_smul,
      act_sub,hu.2,hu.1.one]
  refine ⟨(act_norm hu.1 ψ).trans hg.1,fun v hv => ?_⟩
  rw [energy,ev_post,show Uᴴ * _ * U = _ from he]
  exact hg.2 _ hv

theorem transformed {U : Op (Site L)} (ht : 0 < t) (hg : Ground t (2*t) (2*(2*t)) L ψ)
    (hl : Even (L+3)) (hc : color L i * color L j = -1) (hu : Permutes U) :
    (ev ψ (pair i j)).re ≤ (ev ψ (act U (spin i .z) * act U (spin j .z))).re := by
  have hv := point_ineq ht (lift_ground hg hl hu) hc
  change (ev (U *ᵥ ψ) _).re ≤ (ev (U *ᵥ ψ) _).re at hv
  have he (A) : ev (U *ᵥ ψ) A = ev ψ (act U A) := ev_post ..
  rwa [he,he,hu.2,hu.1.act_mul] at hv

end XY.Square.Dots
