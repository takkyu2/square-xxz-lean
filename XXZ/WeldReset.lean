module

public import XXZ.WeldBundle

/-!
# The additional blank column as a family of rank-one resets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

abbrev Color (α I : Type) := Sum α (I × I)

def start : Color α I → Mat I := Sum.elim p.L p.source

def finish : Color α I → Mat I := Sum.elim p.R (fun _ => p.target)

def edge : Color α I → Color α I → Mat I
  | .inl x, .inl y => p.step x y
  | .inl x, .inr z => p.inject x z
  | .inr _, .inl y => p.B y
  | .inr _, .inr _ => 0

theorem start_psd : ∀ z, (p.start z).PosSemidef := by
  rintro (x|z)
  · exact p.posL x
  apply nonneg_iff_posSemidef.mp
  exact sum_nonneg fun y _ => ((p.posL y).conjTranspose_mul_mul_same (p.inject y z)).nonneg

theorem finish_psd : ∀ z, (p.finish z).PosSemidef := by
  rintro (x|z)
  · exact p.pos x
  apply nonneg_iff_posSemidef.mp
  exact sum_nonneg fun y _ => ((p.pos y).mul_mul_conjTranspose_same (p.B y)).nonneg

theorem inject_sum (h : p.Ready) (x) :
    ∑ z, p.inject x z * p.target * (p.inject x z)ᴴ = p.D x := by
  have he (z) : p.inject x z * p.target * (p.inject x z)ᴴ =
      p.A x * (unitAt z * p.target * (unitAt z)ᴴ) * (p.A x)ᴴ := by
    simp only [inject,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,units_sum,p.target_mass h,one_smul,
    Matrix.mul_one,p.root h]

theorem back_fixed (h : p.Ready) (x) :
    ∑ y, p.edge x y * p.finish y * (p.edge x y)ᴴ = p.finish x := by
  rw [Fintype.sum_sum_type]
  cases x with
  | inl x =>
    simp only [edge,finish,Sum.elim_inl,Sum.elim_inr,p.defect_right x,p.inject_sum h]
    rw [D,add_sub_cancel]
  | inr z => simp [edge,finish,target]

theorem front_fixed (h : p.Ready) (y) :
    ∑ x, (p.edge x y)ᴴ * p.start x * p.edge x y = p.start y := by
  rw [Fintype.sum_sum_type]
  cases y with
  | inl y =>
    simp only [edge,start,Sum.elim_inl,Sum.elim_inr,p.defect_left y]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,p.source_mass h,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,p.normB h]
    rw [D,Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel,L]
  | inr z => simp [edge,start,source]

theorem extra (h : p.Ready) :
    ∑ z, trace (p.start (.inr z) * p.finish (.inr z)) = p.m := by
  simp only [start,finish,Sum.elim_inr]
  rw [← trace_sum,← Matrix.sum_mul,p.source_mass h,Matrix.smul_mul,Matrix.one_mul,
    trace_smul,p.target_mass h,smul_eq_mul,mul_one]

theorem full (h : p.Ready) : ∑ x, trace (p.start x * p.finish x) = p.Z := by
  rw [Fintype.sum_sum_type,p.extra h]
  rfl

def repaired (h : p.Ready) : RailSystem (Color α I) I where
  L := p.start
  R := p.finish
  edge := p.edge
  left := p.start_psd
  right := p.finish_psd
  from_left := p.front_fixed h
  from_right := p.back_fixed h
  mass := by rw [p.full h]; exact p.posZ h

theorem repaired_size (h : p.Ready) : (p.repaired h).size = p.Z := p.full h

def normal (s : Rail α n) : Rail (Color α I) n := Sum.inl ∘ s

theorem normal_mix (h : p.Ready) {s t : Rail α n}
    (hz : s 0 = t 0) (he : s (Fin.last n) = t (Fin.last n)) :
    (p.repaired h).mix n (normal s) (normal t) =
      trace (p.L (s 0) * spanRows p.step s * p.R (s (Fin.last n)) * (spanRows p.step t)ᴴ) := by
  rw [(p.repaired h).mixed (by simp [normal,hz]) (by simp [normal,he])]
  rfl

end Bundle

end XY.Square.Weld
