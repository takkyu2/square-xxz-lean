module

public import XXZ.ColorDues

/-!
# An affine and polynomial bound applicable throughout one phase
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

structure Signal where
  offset : ℤ
  energy : ℤ
  recip : ℤ
  fee : ℤ
  cells : Sheet

def Signal.value (S : Signal) (D : Index) (w : World) (K : ℝ) :=
  (S.offset:ℝ) + S.energy * pressureTest w - (S.recip:ℝ) / K -
    S.fee * |K-1| + money D w S.cells K

def Backed (D : Index) (q : Bool) (S : Signal) :=
  ∀ {K : ℝ} (hk : 0 < K), 1/3 ≤ K → K ≤ 2 → mainAxis q (1/2) K →
    ∃ r : ℝ, 0 < r ∧ Claim hk q r (fun w => S.value D w K + r/2000)

def signalOf (c e u v : ℤ) (k : ℕ) (G : Sheet) : Signal :=
  ⟨1000*c-u,4000*e,v,27000*k,G⟩

theorem backed (h : EligibleSheet D A q c e k G) (hf : covered A u v) :
    Backed D q (signalOf c e u v k G) := by
  intro K hk hl hu hq
  refine ⟨(amountScale:ℝ)*A.atom, mul_pos amount_pos (covered_pos hf).1, ?_⟩
  apply ((h hk hl hu hq).mul amount_pos.le).replace
  filter_upwards with w ht he
  have hr : ratio w = K := by rw [ratio,ht,he]; ring
  rw [proceedsOf,hr,mul_sub,mul_div_cancel₀ _ amount_pos.ne']
  simp only [Signal.value,signalOf]
  push_cast
  linarith only [covered_ok hf hk]

variable {S T : Signal}

theorem Backed.detect (h : Backed D q S) (hk : 0 < K) (hl : 1/3 ≤ K) (hu : K ≤ 2)
    (hq : mainAxis q (1/2) K)
    (hb : ∀ᶠ w in large, w.t = 1/2 → w.K = K → 0 ≤ S.value D w K) :
    Detected (1/2) K (mainWeight q) (1/2000) := by
  obtain ⟨r,hr,ha⟩ := h hk hl hu hq
  apply ha.detect_strict hr
  filter_upwards [hb] with w hw ht he
  linarith only [hw ht he]

end XY.Square.Dots.Prism
