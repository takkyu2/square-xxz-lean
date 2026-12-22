module

public import XXZ.PrismClaim

/-!
# Transferring a spatial bound to the prevalent component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Ledger Factor Spins

variable {q : Bool} {r s a b : ℝ} {f g : World → ℝ} {hK : 0 < K}

def mainWeight (q : Bool) : ℝ := if q then 1 else 0

theorem main_mem (q : Bool) : mainWeight q ∈ Set.Icc (0:ℝ) 1 := by
  cases q <;> norm_num [mainWeight]

theorem main_eq (hl : Even (L+3)) (ht : 0 < t) (hK : 0 < K)
    (hg : Ground t K (2*K) L ψ) (hf : Ground t K (2*K) L φ) (q) :
    spectrum hg q 0 1 = blended hf (mainWeight q) 0 1 := by
  have he (i) : modeCost hg q (liftSite L i) 0 = modeCost hf q (liftSite L i) 0 := by
    rw [modeCost,modeCost,Bands.coeff,Bands.coeff,one_sided,one_sided,Poles.unique hl ht hK hf hg]
  rw [central hl ht hg]
  simp only [he,← central hl ht hf,blended,mix_apply,mainWeight]
  cases q <;> simp

theorem Claim.detect (h : Claim hK q r f) (hr : 0 < r)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in large, w.t = 1/2 → w.K = K → b*r-ε ≤ f w) :
    Detected (1/2) K (mainWeight q) b := by
  have hn : 2 ≤ Bank := by decide
  refine ⟨here Bank,here_cofinal hn,here_even hn,fun c hc => ?_⟩
  let ε := (b-c)*r/2
  have hε : 0 < ε := half_pos (mul_pos (sub_pos.mpr hc) hr)
  filter_upwards [h ε hε,(limit hK).eventually (hl ε hε)] with i hi h' ψ hg
  let w := selected hK i
  have hh : c ≤ peak q w := by
    apply le_of_mul_le_mul_left _ hr
    have he := h' rfl rfl
    change f w ≤ _ + ε at hi
    unfold w ε at *
    linarith only [hi,he]
  have hw : Ground (1/2) K (2*K) (here Bank i) w.ψ := w.hg
  rw [← main_eq (here_even hn i) (by norm_num) hK hw hg]
  exact (le_div_iff₀ (volume_pos w.L)).mp hh

theorem Claim.detect_strict (h : Claim hK q r f) (hr : 0 < r)
    (hl : ∀ᶠ w in large, w.t = 1/2 → w.K = K → b*r ≤ f w) :
    Detected (1/2) K (mainWeight q) b := by
  apply h.detect hr
  intro ε hε
  filter_upwards [hl] with w hw ht hk
  exact (sub_le_self _ hε.le).trans (hw ht hk)

end XY.Square.Dots.Prism
