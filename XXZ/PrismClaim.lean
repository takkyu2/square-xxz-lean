module

public import XXZ.PrismSpectral

/-!
# Combining spectral inequalities evaluated on the same state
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

variable {M : Moments}

def chargeAt (v : Ledger.Note) (r : ℝ) :=
  ((v.2:ℝ) / Spins.common * r + 30000000) / unitPrice + 1/50000

theorem margin_le_at (v : Ledger.Note) (r : ℝ) (h : Eligible M) (C : Chart) :
    margin C (Ledger.unroll v.1) M - chargeAt v r ≤
      evenPart C M / unitPrice - finalBill v M r := by
  have hh := Spins.difference (Ledger.unroll v.1) h
  have h1 : (v.2:ℝ) / Spins.common * r = ((v.2:ℝ) / tableDen) / squareFee * r := by
    rw [fee_eq,div_div,mul_comm squareFee]
  have h2 : finalBill v M r =
      (oddTerms (Ledger.unroll v.1) M / squareFee + (v.2:ℝ)/Spins.common*r) / unitPrice + 1/50000 := by
    rw [finalBill,h1,Ledger.value,squareFee]
    ring
  rw [h2,margin,chargeAt,add_div,add_div,add_div]
  have hv := div_le_div_of_nonneg_right hh unit_pos.le
  rw [add_div] at hv
  linarith only [hv]

def groundAt (hK : 0 < K) (L : ℕ) (hl : Even (L+3)) : World :=
  let r := representative (by norm_num : (0:ℝ)<1/2) hK hl
  ⟨L,1/2,r.choose,by norm_num,hl,K,hK,r.choose_spec.1,r.choose_spec.2⟩

def selected (hK : 0 < K) (i : ℕ) := groundAt hK (here Bank i) (here_even (by decide) i)

theorem limit (hK : 0 < K) : Tendsto (selected hK) atTop large :=
  tendsto_comap_iff.mpr (here_cofinal (show 2 ≤ Bank by decide))

def peak (q : Bool) (w : World) := spectrum w.hg q 0 1 / volume w.L

def Claim (hK : 0 < K) (q : Bool) (r : ℝ) (f : World → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, f (selected hK i) ≤ r * peak q (selected hK i) + ε

variable {q : Bool} {r s a b : ℝ} {f g : World → ℝ} {hK : 0 < K}

theorem Claim.add (h : Claim hK q r f) (k : Claim hK q s g) :
    Claim hK q (r+s) (fun w => f w + g w) := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε),k (ε/2) (half_pos hε)] with i hi hi'
  linarith only [hi,hi']

theorem Claim.mul (h : Claim hK q r f) (ha : 0 ≤ a) :
    Claim hK q (a*r) (fun w => a*f w) := by
  intro ε hε
  have he : 0 < a+1 := by positivity
  have h' := div_pos hε he
  filter_upwards [h _ h'] with i hi
  linarith only [h',mul_le_mul_of_nonneg_left hi ha,div_mul_cancel₀ ε he.ne']

theorem Claim.replace (h : Claim hK q r f)
    (he : ∀ᶠ w in large, w.t = 1/2 → w.K = K → g w ≤ f w) :
    Claim hK q r g := by
  intro ε hε
  filter_upwards [h ε hε,(limit hK).eventually he] with i hi hi'
  exact (hi' rfl rfl).trans hi

end XY.Square.Dots.Prism
