module

public import XXZ.CrossingJet

/-!
# A block of ladder factors without any fixed-charge condition
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Upper Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {p : ℂ[X]} {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}

def lin (i : Bool) : List Y → Op Y
  | [] => 0
  | x::l => ladder x i + lin i l

def quad (i : Bool) : List Y → Op Y
  | [] => 0
  | x::l => ladder x i * lin i l + quad i l

def full (i : Bool) : List Y → Op Y
  | [] => 1
  | x::l => ladder x i * full i l

theorem single_pos (x : Y) (i : Bool) : Tower.Positive (ladder x i) := by
  intro v hv σ
  rw [Pi.zero_apply,ladder_apply]
  split
  · exact hv (Function.update σ x (!i))
  exact le_rfl

theorem lin_pos (i : Bool) (l : List Y) : Tower.Positive (lin i l) := by
  induction l with
  | nil => simp [Tower.Positive,lin]
  | cons x l ih =>
    intro v hv
    rw [lin,add_mulVec]
    exact add_nonneg (single_pos x i _ hv) (ih _ hv)

theorem quad_pos (i : Bool) (l : List Y) : Tower.Positive (quad i l) := by
  induction l with
  | nil => simp [Tower.Positive,quad]
  | cons x l ih =>
    intro v hv
    rw [quad,add_mulVec,← mulVec_mulVec]
    exact add_nonneg (single_pos x i _ (lin_pos _ _ _ hv)) (ih _ hv)

theorem block (h : Jet M n A B V) (i : Bool) (s : ℝ)
    (hs : ∀ x : Y, Upper.Line 1 (pulse ((s:ℂ) • ladder x i))) (l : List Y) :
    ∃ P, Jet P (l.length+n) ((s:ℂ) • lin i l + A)
      ((s:ℂ)^2 • quad i l + (s:ℂ) • (lin i l * A) + B)
      ((s:ℂ)^l.length • (full i l * V)) := by
  induction l with
  | nil => exact ⟨M,by simpa [lin,quad,full]⟩
  | cons x l ih =>
    obtain ⟨P,hP⟩ := ih
    have hh := hP.step (hs x) ((fixed_ladder x i).smul (Complex.conj_ofReal s))
    rw [List.length_cons,Nat.succ_add,lin,quad,full]
    refine ⟨fun z => pulse ((s:ℂ) • ladder x i) z * P z,?_⟩
    convert hh using 1
    · module
    · simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_add,add_mul]
      module
    · simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ',mul_assoc]
      rw [mul_comm (s:ℂ)]

theorem pair_block (l m : List Y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ P, Jet P (l.length+m.length)
      ((-a:ℂ) • lin true l + (b:ℂ) • lin false m)
      ((a:ℂ)^2 • quad true l - ((a:ℂ)*b) • (lin true l * lin false m)
        + (b:ℂ)^2 • quad false m)
      (((-a:ℂ)^l.length*(b:ℂ)^m.length) • (full true l * full false m)) := by
  obtain ⟨M,hM⟩ := block (Jet.one Y) false b (fun x => ladder_line x false hb) m
  have hs (x : Y) : Upper.Line 1 (pulse (↑(-a:ℝ) • ladder x true)) := by
    simpa [signed] using! ladder_line x true ha
  obtain ⟨P,hP⟩ := block hM true (-a) hs l
  simp only [Complex.ofReal_neg,add_zero,mul_zero,smul_zero,mul_one,Matrix.mul_smul,
    smul_smul,neg_sq,neg_mul,neg_smul,← sub_eq_add_neg] at hP
  rw [neg_smul]
  exact ⟨P,hP⟩

end XY.Square.Crossing
