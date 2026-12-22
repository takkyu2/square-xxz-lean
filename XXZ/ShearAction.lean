module

public import XXZ.ShearDecrease
public import XXZ.GenFactor
public import XXZ.PureLinks

/-!
# Stable exponentials of a finite sum of annihilation operators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X}

def lowering (T : Finset X) := ∑ i ∈ T, ladder i false

def letters (l : List X) (d : Bool) : Word X := l.map (fun i => (i,d))

def source (T : Finset X) (d : Bool) := ∑ i ∈ T, coeff (i,d) • ladder i d

theorem exponent (l : List X) (hl : l.Nodup) (d : Bool) (z : ℂ) (A B : Op X) (u : Wave X) :
    gen (letters l d) z (fun w => ev u (A * wordOp w * B)) =
      ev u (A * exp (z • source l.toFinset d) * B) := by
  induction l generalizing A with
  | nil => simp [gen,letters,source]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have he : Commute (z • (coeff (i,d) • ladder i d)) (z • source l.toFinset d) := by
      apply Commute.smul_left
      apply Commute.smul_left
      apply Commute.smul_right
      apply Commute.sum_right
      intro j hj
      exact (show Commute (ladder i d) (ladder j d) from ladder_commute
        (by rintro rfl; exact hi (List.mem_toFinset.mp hj)) _ _).smul_right _
    have hu : source (i::l).toFinset d = coeff (i,d) • ladder i d + source l.toFinset d := by
      simp [source,hi]
    rw [hu,smul_add,Matrix.exp_add_of_commute _ _ he,exp_nil (A:= z • (coeff (i,d) • ladder i d)) (by
      simp only [Matrix.smul_mul,Matrix.mul_smul,ladder_nilpotent,smul_zero])]
    rw [show letters (i::l) d = (i,d)::letters l d from rfl,gen,ih hl]
    simp only [wordOp_cons,← Matrix.mul_assoc]
    rw [ih hl]
    simp only [Matrix.mul_add,mul_one,Matrix.mul_smul,add_mul,
      Matrix.smul_mul,ev_add,ev_smul]

omit [Fintype X] in
theorem source_false (T : Finset X) : source T false = lowering T := by
  simp [source,lowering,coeff]

theorem source_true (T : Finset X) : source T true = -(lowering T)ᴴ := by
  simp [source,lowering,coeff,conjTranspose_sum,ladder_adj,sum_neg_distrib]

def test (u : Wave X) (T : Finset X) (x y : ℂ) :=
  ev u (exp (x • -(lowering T)ᴴ) * exp (y • lowering T))

theorem regular (h : StableTable (pureMoments u)) (T : Finset X) :
    Pair (letters T.toList true).length (letters T.toList false).length (test u T) := by
  have he : two (pureMoments u) (letters T.toList true) (letters T.toList false) = test u T := by
    funext x y
    have hg (w : Word X) : gen (letters T.toList false) y (fun v => pureMoments u (w++v)) =
        ev u (wordOp w * exp (y • lowering T)) := by
      simpa only [pureMoments,wordOp_append,mul_one,toList_toFinset,source_false] using
        exponent T.toList T.nodup_toList false y (wordOp w) 1 u
    simp only [two,hg]
    simpa only [one_mul,toList_toFinset,source_true,test] using
      exponent T.toList T.nodup_toList true x 1 (exp (y • lowering T)) u
  rw [← he]
  exact h.pair _ _

def run (T : Finset X) (u : Wave X) (z : ℂ) := exp (z • lowering T) *ᵥ u

theorem real_mass (T : Finset X) (u : Wave X) (s : ℝ) :
    diagVal (test u T) s = (mass (run T u (β*s)):ℂ) := by
  rw [diagVal,test,run,← ev_square,← Matrix.exp_conjTranspose,conjTranspose_smul,
    Complex.star_def,map_mul,Complex.conj_ofReal,show conj β = -α by simp [α,β]; ring,
    neg_mul,neg_smul,smul_neg]

theorem left_lower (hu : Plain u) (T : Finset X) : (ev u (lowering T)).im = 0 :=
  (Fixed.sum T (fun i _ => fixed_ladder i false)).real hu

theorem order (u : Wave X) (T : Finset X) :
    (ev u (lowering T)).re = ∑ i ∈ T, (ev u (ladder i false)).re := by
  rw [lowering,ev_sum,Complex.re_sum]

theorem norm_upper (hu : StableTable (pureMoments u)) (hv : Plain u)
    (hc : -(curvature (test u T)).re ≤ b) (hb : 0 ≤ b)
    (hs : 0 < s) (ha : a+4*s*b ≤ 2*(ev u (lowering T)).re)
    (ho : dx (test u T) 0 0 = ev u (-(lowering T)ᴴ))
    (hr : dy (test u T) 0 0 = ev u (lowering T)) :
    mass (run T u (β*s)) ≤ Real.exp (-a*s) := by
  have hz : ev u (-(lowering T)ᴴ) = -ev u (lowering T) := by
    have he : conj (ev u (lowering T)) = ev u (lowering T) :=
      Complex.ext rfl (by rw [Complex.conj_im,left_lower hv,neg_zero])
    rw [← neg_one_smul ℂ,ev_smul,ev_adjoint,he,neg_one_mul]
  rw [← Complex.ofReal_re (mass _),← real_mass]
  apply decrease (regular hu T) (by rw [ho,hr,hz,neg_add_cancel]) _ hs hc hb
  · rw [ho,hr,hz,α,β]
    simp only [Complex.add_re,Complex.mul_re,Complex.one_re,Complex.neg_re,
      Complex.add_im,Complex.one_im,Complex.neg_im,Complex.I_re,Complex.I_im]
    linarith only [ha]
  intro r _
  exact ⟨_,mass_nonneg _,real_mass ..⟩

end XY.Square.Shear
