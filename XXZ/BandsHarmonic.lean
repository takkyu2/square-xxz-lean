module

public import XXZ.BandsTransfer

/-!
# Cosine harmonics and the orbit basis on a folded Brillouin zone
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}

def harm (i : ℤ) (x : ℝ) := cos (π*x*i)

def basis (z : Cell) (x y : ℝ) :=
  (harm z.1 x * harm z.2 y + harm z.2 x * harm z.1 y)/2

def dispersion (x y : ℝ) := (cos (π*x) + cos (π*y))/2

theorem harm_bounds (i : ℤ) (x : ℝ) : |harm i x| ≤ 1 := abs_cos_le_one _

theorem basis_bound (z : Cell) (x y : ℝ) : |basis z x y| ≤ 1 := by
  have h (i j) : |harm i x * harm j y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (harm_bounds ..)).trans (harm_bounds ..)
  rw [basis,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num)).mpr ((abs_add_le ..).trans
    ((add_le_add (h _ _) (h _ _)).trans (by norm_num)))

theorem basis_zero (z : Cell) : basis z 0 0 = 1 := by norm_num [basis,harm]

theorem basis_sym (x y : ℝ) : SquareSym (fun z => basis z x y) := by
  constructor <;> intro i j <;> simp [basis,harm,cos_neg,add_comm]

theorem basis_rep (z : Cell) (x y : ℝ) : basis (rep z) x y = basis z x y :=
  (basis_sym x y).at_rep z

theorem basis_swap (z : Cell) (x y : ℝ) : basis z y x = basis z x y := by
  rw [basis,basis]
  ring

def rawCoord (c : Coord L) := 2*(c.val:ℝ)/(L+3:ℝ)

theorem angular (p : Site L) (d : Bool) (i : ℤ) :
    tone p (project L (i • step d)) =
      Complex.exp ((π*rawCoord (component p d)*i:ℝ) * Complex.I) := by
  let w (n : ℤ) := tone p (project L (n • step d))
  let z (n : ℤ) := Complex.exp ((π*rawCoord (component p d)*n:ℝ) * Complex.I)
  let u := tone p (project L (step d))
  have hu : u ≠ 0 := by rw [← norm_ne_zero_iff,norm_tone]; norm_num
  have hw (j : ℤ) : w (j+1) = w j * u := by
    unfold w u
    rw [add_smul,one_smul,project_add,tone_add]
  have hz (j : ℤ) : z (j+1) = z j * u := by
    unfold u z
    rw [tone_angle,← Complex.exp_add]
    congr 1
    unfold angle rawCoord
    push_cast
    ring
  change w i = z i
  induction i using Int.induction_on with
  | zero => simp [w,z]
  | succ i ih => rw [hw,hz,ih]
  | pred i ih =>
    apply mul_right_cancel₀ hu
    rw [← hw,← hz,sub_add_cancel,ih]

theorem harm_tone (p : Site L) (d : Bool) (i : ℤ) :
    harm i (rawCoord (component p d)) = (tone p (project L (i • step d))).re := by
  rw [angular,Complex.exp_ofReal_mul_I_re]
  rfl

theorem raw_dispersion (p : Site L) :
    dispersion (rawCoord p.1) (rawCoord p.2) = gamma p := by
  have he (d) : cos (π*rawCoord (component p d)) = cosP p d := by
    simpa [harm,cosP] using harm_tone p d 1
  exact congrArg (fun z : ℝ => z/2) (congrArg₂ (· + ·) (he false) (he true))

end XY.Square.Bands
