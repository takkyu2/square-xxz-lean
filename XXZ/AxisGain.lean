module

public import XXZ.AxisBatch

/-!
# Uniform local swap estimates including both pair channels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Switch

open Finset EasyAxis

variable {L : ℕ} {t K s ε : ℝ} {ω η : State} {X : Type} [Fintype X] {m : Table X}
  {p : Config X → ℝ} {f g : Bool ↪ X}

def Controlled (t K : ℝ) (ω : State) (C : ℕ → ℝ) (A : ℝ) :=
  ∀ L, ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ (y : Site L) (a : Bool),
    score t K (2*K) (blend ε (Diag.prob (sampleBox ω L)) (edge L y a)) (edge L y a) -
      amount t K (2*K) (sampleBox ω L) (edge L y a) ≤ 4*C L + 8*A*ε

theorem controlled (h : Best t K s ω) (ht : 0 < t) (hp : 0 ≤ s) :
    ∃ C A, 0 ≤ A ∧ Tendsto C atTop (𝓝 0) ∧ Controlled t K ω C A := by
  obtain ⟨C,hC,hvC,bound⟩ := h.allowance
  have hj := scale_nonneg t K (2*K)
  refine ⟨C,3*scale t K (2*K)+4*s,by positivity,hvC,?_⟩
  intro L ε hε y a
  obtain ⟨S,hs,hv⟩ := packing L a
  let n := sampleBox ω L
  let p := Diag.prob n
  let c := score t K (2*K) (blend ε p (edge L y a)) (edge L y a) - amount t K (2*K) n (edge L y a)
  let D := 3 * scale t K (2*K) + 4*s
  let d := D * ε
  have hm : n ∈ ensembles (Site L) := sampleBox_mem h.1.1 L
  have hr := ensemble_family hm
  have hd : 0 ≤ 3 * scale t K (2*K) * ε := mul_nonneg (by positivity) hε.1
  obtain ⟨q,hq,hl,hext,hg,_⟩ := batch_pair (prob_law hm) hε ht K (fun x => edge L x a) (S := S) hs
  have hf (z : Site L) (b) : gains c a S z b - taxes d a S z b ≤
      credit t K s (root q) (edge L z b) - credit t K s n (edge L z b) := by
    have hx : gains c a S z b - taxes (3 * scale t K (2*K) * ε) a S z b ≤
        amount t K (2*K) (root q) (edge L z b) - amount t K (2*K) n (edge L z b) := by
      rw [← score_root hq]
      by_cases he : z ∈ S ∧ b = a
      · rw [gains,ite_eq_left he,he.2]
        have hn : 0 ≤ taxes (3 * scale t K (2*K) * ε) a S z a := mul_nonneg hd
          (Finset.sum_nonneg fun _ _ => contact_nonneg ..)
        refine (sub_le_self _ hn).trans ?_
        unfold c p
        rw [gain_shift (uniform ω L) hr t K (2*K) ε y z a]
        exact sub_le_sub (hg z he.1) le_rfl
      rw [gains,ite_eq_right he,taxes]
      linarith only [hl (edge L z b),amount_le hr ht K (2*K) (edge L z b)]
    have hy := mul_le_mul_of_nonneg_left ((sub_le_sub (extra_le hm (edge L z b)) le_rfl).trans
      (hext (edge L z b))) (show 0 ≤ 2*s by positivity)
    unfold credit taxes d D
    unfold taxes at hx
    linarith only [hx,hy]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hf z b
  unfold n root at hh
  simp only [Finset.sum_sub_distrib,gains_sum,taxes_sum,pure_credit,sample_credit] at hh
  have hmass : mass (rootWave q) = 1 := by
    simp [mass,rootWave,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hq.nonneg _),hq.mass]
  have hu := mul_le_mul_of_nonneg_left (bound L _ hmass) (volume_pos L).le
  have hs' : 0 < (S.card : ℝ) := by linarith only [hv,volume_pos L]
  apply le_of_mul_le_mul_left _ hs'
  change S.card * c ≤ _
  unfold d D at hh
  linarith only [hh,hu,mul_le_mul_of_nonneg_right hv (hC L)]

end XY.Square.Switch
