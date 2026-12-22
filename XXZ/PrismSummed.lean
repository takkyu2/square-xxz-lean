module

public import XXZ.PrismBilinear

/-!
# The exact anisotropy polynomial for a given spatial moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

variable {D : Index} {l l' r r' z z' : Spins.Terms}

theorem Compiled.left (a : Compiled D l r z) (b : Compiled D l' r z') :
    Compiled D (l++l') r (z++z') := by
  filter_upwards [a,b] with w hw he d
  simp only [cross_eq,suma,total_append] at *
  rw [hw,he]

theorem Compiled.right (a : Compiled D l r z) (b : Compiled D l r' z') :
    Compiled D l (r++r') (z++z') := by
  filter_upwards [a,b] with w hw he d
  simp only [cross_eq,suma,total_append,total_add] at *
  rw [hw,he]

theorem Compiled.simplify (a : Compiled D l r z) (h : (Spins.clean z == z') = true) :
    Compiled D l r z' := by
  filter_upwards [a] with w hw d
  rw [← beq_iff_eq.mp h,clean_sum,hw]

def Expanded (D : Index) (a : Bool) (n : ℕ) (v : Cell) (z : Spins.Terms) : Prop :=
  ∀ᶠ w in large, ∀ d, suma z (mon D w d) =
    2^n * sample w d v (n/2) ((n+1)/2) (dye a)

theorem moments_expanded {a : Bool} {v : Cell} {s : List ℕ} {b : ℕ}
    (h : Column 330 a (n/2) l) (k : Column 330 a ((n+1)/2) r)
    (hs : soundShift s b v) (hr : ready s b r)
    (hz : Compiled D l (moved b r) z) : Expanded D a n v z := by
  filter_upwards [centered h,moved_wave k hs hr,hz] with w hl hv hw d
  rw [hw,sample,cross]
  have he := congrArg₂ (fun A B : Op (Site w.L) => ev w.ψ (Aᴴ * B)) (hl d) (hv d)
  rw [conjTranspose_smul,conjTranspose_smul,Complex.star_def,map_pow,map_ofNat,
    Complex.conj_I,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,← pow_add,
    show n/2+(n+1)/2=n by omega,ev_smul] at he
  rw [← he,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_pow,Complex.re_ofReal_mul]

end XY.Square.Dots.Prism
