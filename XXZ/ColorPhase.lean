module

public import XXZ.ColorDiagonal

/-!
# Extracting a common complex phase before multiplying binary words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

open Spins

variable {b : Sector} {j k i : ℕ} {l v : Terms}

def scalar (j : ℕ) := Complex.I ^ j
def normalized (w : World) (j : ℕ) (x : Atom) := scalar j • matrix w x

theorem scalar_ok (n) : conj (scalar n) * scalar n = 1 := by
  rw [scalar,map_pow,← mul_pow,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_pow]

theorem pair_norm (w j x y) :
    pairVal w (normalized w j x) (normalized w j y) = regular w x y := by
  rw [pairVal,normalized,normalized,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Complex.star_def,smul_smul,scalar_ok,one_smul]
  rfl

theorem pulse_norm (w j x y) :
    pulse w (normalized w j x) (normalized w j y) = pulse w (matrix w x) (matrix w y) := by
  rw [pulse,normalized,normalized,gen,ad_smul,smul_comm (w.t:ℂ)⁻¹ (scalar j),conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,Complex.star_def,smul_smul (conj (scalar j)) (scalar j),
    scalar_ok,one_smul]
  rfl

def mapBack (x : Atom) := x.keys.map (Prod.map Prism.here id)

def amount (j : ℕ) (x : Atom) := Nat.add (Nat.add j (x.keys.length%2)) (countY (mapBack x))
def encode (j : ℕ) (x : Atom) : ℕ × ℤ :=
  (unitKey 0 (Prism.code (mapBack x)),Int.mul x.sign (Dots.coeff (amount j x)))

def encodable (j : ℕ) (x : Atom) :=
  (place home (mapBack x) == x.keys) && clear (mapBack x) &&
    (Dots.coeff (amount j x) != 0)

set_option exponentiation.threshold 2048 in
theorem basis_code {l : Trace} (h : clear l) : Prism.basis (Prism.code l) := by
  induction l with
  | nil =>
    rw [Prism.code]
    exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  | cons a l ih =>
    simp only [clear,Bool.and_eq_true,Nat.blt_eq] at h
    exact basis_product (single_basis h.1.1 _) (ih h.2)

theorem phase_ok (j) (h : Dots.coeff j ≠ 0) : Complex.I^j = (Dots.coeff j:ℂ) := by
  have hu : Complex.I ^ 4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num
  rw [show Complex.I^j = Complex.I^(j%4) by
    conv_lhs => rw [← Nat.mod_add_div j 4,pow_add,pow_mul,hu,one_pow,mul_one]]
  unfold Dots.coeff at *
  have hj : j%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases j%4 <;> norm_num [pow_succ] at *

theorem encodes (h : encodable j x) :
    ∀ᶠ w in large, ∀ d, rowOp w home d [encode j x] = normalized w j x := by
  simp only [encodable,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  filter_upwards [letters home_inj h.1.2] with w hw d
  rw [h.1.1] at hw
  have he : twist x.keys.length = Complex.I^(x.keys.length%2) := by
    have hh : x.keys.length%2 < 2 := Nat.mod_lt _ (by decide)
    unfold twist
    interval_cases x.keys.length%2 <;> simp
  rw [rowOp,lin,total_cons,total_nil,add_zero,normalized,matrix,hw,he,encode,
    elem_value _ _ _ _ (basis_code h.1.2),pow_zero,one_smul]
  change ((x.sign * Dots.coeff (amount j x):ℤ):ℂ) • _ = _
  rw [Int.cast_mul,← phase_ok _ h.2,scalar,amount,Nat.add_eq,Nat.add_eq,pow_add,pow_add,
    smul_smul,smul_smul,smul_smul]
  congr 1
  ring

end XY.Square.Dots.SpinForm
