module

public import XXZ.KickValue
public import XXZ.NearMode

/-!
# A single transverse pin at the period boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}
variable {ι : Type} {F : Filter ι} {l : Road F p}
  {α β γ : Vecs l} {P Q R S M₁ M₂ : Ops l} {m j : Pts l} {r₁ : ι → ℝ}
variable {d : Clock l} {n₁ n₂ : ℕ} {G H₁ H₂ : ∀ i, Wave (Site (l.L i)) → ℝ}

def stem (d : Clock l) (m : Pts l) : Ops l := fun i => (d.s i ^ 2) • W (m i)

def force (d : Clock l) (m : Pts l) (x : ℝ) : Ops l :=
  fun i => exp ((x:ℂ) • stem d m i)

def fee (d : Clock l) (m : Pts l) (P : Ops l) (i) (x : ℝ) :=
  price (stem d m i) (P i) (2*d.s i^2) x

theorem stem_vertical (d : Clock l) (m : Pts l) (i) : Vertical (stem d m i) := by
  rw [stem,← Complex.coe_smul]
  refine ⟨herm_scaled (W_h _) _,?_⟩
  intro z hz
  rw [smul_smul]
  apply (probe_W _).ready
  rw [Complex.re_mul_ofReal]
  exact mul_nonneg hz.le (sq_nonneg _)

theorem force_eq (d : Clock l) (m : Pts l) (x : ℝ) (i) :
    force d m x i = exp ((d.s i^2) • (x • W (m i))) := by
  rw [force,stem,Complex.coe_smul,smul_comm]

theorem field_jet (d : Clock l) (m : Pts l) (x : ℝ) :
    Jet d 0 (diff d 0 (force d m x)) (fun i v => x*Pulse.val v (W (m i))) := by
  let P : Ops l := fun i => x • W (m i)
  have hp (i) : ‖P i‖ ≤ |x| := by
    rw [show P i = x • W (m i) from rfl,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (XY.Square.Near.w_le _)
  have hj : Jet d 0 P (fun i v => x*Pulse.val v (W (m i))) := by
    refine ⟨⟨|x|,Eventually.of_forall hp⟩,?_⟩
    intro α _
    simp only [P,val_scale,sub_self]
    exact tendsto_const_nhds
  have he := d.sq0.const_mul (2*|x|^2)
  rw [mul_zero] at he
  apply approx hj he
  have hv := d.sq0.mul_const |x|
  rw [zero_mul] at hv
  filter_upwards [hv.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi
  have hh : ‖(d.s i^2) • P i‖ ≤ d.s i^2 * |x| := by
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hp i) (sq_nonneg _)
  rw [force_eq,d.pow 0,pow_zero,sub_sub]
  apply (Kick.first (hh.trans hi)).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

theorem Jet.force (h : Jet d n P G) (m : Pts l) (x : ℝ) :
    ∃ Q, Jet d n Q (fun i v => x*Pulse.val v (W (m i)) + G i v) ∧
      ∀ i, fee d m (main d n P) i x = pay d (main d n Q) i := by
  have hh := (field_jet d m x).mul h
  rw [zero_add] at hh
  refine ⟨_,hh,fun i => ?_⟩
  have he := main_mul d 0 n (diff d 0 (Kick.force d m x)) P i
  rw [zero_add,main_diff] at he
  rw [pay,← he]
  rfl

end XY.Square.Kick
