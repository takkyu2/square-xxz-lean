module

public import XXZ.PrismSingle
public import XXZ.PrismCorrection

/-!
# Reading ordered products, including coincident sites, in the real spin basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D : Index} {a : Product} {r : ℤ} {p : ℕ → Cell}

def swaps : Trace → ℤ
  | [] => 1
  | a::l => Int.mul (twistSign (singleBit a.1 a.2) (code l)) (swaps l)

def inRange (l : Trace) := l.all fun a => Nat.blt a.1 1024

theorem letters_mul {l : Trace} (hl : inRange l) :
    ∀ᶠ w in large, run w (place home l) =
      ((Complex.I ^ countY l)*(swaps l:ℂ)) • string w home (code l) := by
  induction l with
  | nil => simp [place,run,countY,code,empty,swaps]
  | cons a l ih =>
    simp only [inRange,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hl
    filter_upwards [product_eq home_inj (singleBit a.1 a.2) (code l),ih hl.2] with w hw he
    change ink w (home a.1) a.2 * run w (place home l) =
      (Complex.I^(offset a.2+countY l)*((twistSign (singleBit a.1 a.2) (code l) * swaps l : ℤ):ℂ))
      • string w home (code (a::l))
    rw [single_bit _ _ _ hl.1,he,Matrix.smul_mul,Matrix.mul_smul,hw,
      smul_smul,smul_smul,pow_add,code,Int.cast_mul]
    congr 1
    ring

def phase (q : Product) := Int.mul (Dots.coeff (Nat.add q.1 (countY q.2))) (swaps q.2)
def realPart (w : World) (q : Product) := (ev w.ψ (unitOp w home q)).re

theorem real_eq (h : inRange a.2) :
    ∀ᶠ w in large, realPart w a = (phase a:ℝ) * measured w home (code a.2) := by
  filter_upwards [letters_mul h] with w hw
  rw [realPart,unitOp,hw,smul_smul,← mul_assoc,← pow_add,ev_smul,← measure_complex,
    ← Complex.ofReal_intCast,Complex.mul_re,Complex.mul_re,pow_re,
    Complex.ofReal_im,Complex.ofReal_im,mul_zero,sub_zero,mul_zero,sub_zero,
    Complex.ofReal_re,Complex.ofReal_re]
  exact congrArg (fun x : ℝ => x * measured w home (code a.2)) (Int.cast_mul ..).symm

def oneColor (τ : Tickets D) (q : Product) (j : ℕ) : Page :=
  let x := bif phase q == 0 || skew (code q.2) then none else term τ 0 (phase q) (code q.2) j
  ⟨inRange q.2 && x.ok,x.items⟩

theorem oneColor_ok (τ : Tickets D) (q j) :
    Valid D (oneColor τ q j) (fun w _ => realPart w q) := by
  unfold oneColor
  simp only [cond_eq_ite]
  split
  · rename_i h
    intro he
    have hh := (Bool.and_eq_true _ _).mp he
    have hz : ∀ᶠ w in large, (phase q:ℝ)*measured w home (code q.2) = 0 := by
      rcases Bool.or_eq_true _ _ |>.mp h with hu|hv
      · exact Eventually.of_forall fun _ => by rw [beq_iff_eq.mp hu,Int.cast_zero,zero_mul]
      filter_upwards [skew_ev home_inj (u:=code q.2) (beq_iff_eq.mp hv)] with w hw
      rw [hw,mul_zero]
    filter_upwards [real_eq (a:=q) hh.1,hz] with w ha hb d
    exact (ha.trans hb).symm
  intro he
  have hh := (Bool.and_eq_true _ _).mp he
  filter_upwards [real_eq (a:=q) hh.1,term_ok τ 0 (phase q) (code q.2) j hh.2] with w ha hb d
  rw [ha,← mul_one (phase q:ℝ),← pow_zero d]
  exact hb d

def sumColor (τ : Tickets D) (f : Index) : Poly → ℕ → Page
  | [],_ => none
  | q::l,i => join (oneColor τ q (f i)) (sumColor τ f l (Nat.succ i))

theorem sumColor_ok (τ : Tickets D) (f l i) :
    Valid D (sumColor τ f l i) (fun w _ => (ev w.ψ (evaluate w home l)).re) := by
  induction l generalizing i with
  | nil => simpa [sumColor,evaluate] using Valid.none D
  | cons q l ih =>
    simpa only [sumColor,evaluate,total_cons,ev_add,Complex.add_re,realPart] using
      (oneColor_ok τ q (f i)).join (ih i.succ)

end XY.Square.Dots.Prism
