module

public import XXZ.PoleFull

/-!
# The energy measure of one real Fourier probe, without removing zero energies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}

abbrev Law := (ℝ → ℝ) →ₗ[ℝ] ℝ

def atOp (h : H.IsHermitian) (f : ℝ → ℝ) :=
  resolve h (fun i => (f (h.eigenvalues i):ℂ))

def read (h : H.IsHermitian) (v : Wave X) : Law where
  toFun f := ∑ i, ‖br (XY.mode h i) v‖^2 * f (h.eigenvalues i)
  map_add' f g := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem read_op (h : H.IsHermitian) (v : Wave X) (f : ℝ → ℝ) :
    read h v f = (ev v (atOp h f)).re := (resolve_ev h _ _).symm

theorem atOp_mul (h : H.IsHermitian) (f g : ℝ → ℝ) :
    atOp h f * atOp h g = atOp h (fun x => f x * g x) := by
  simp only [atOp,resolve_mul,Complex.ofReal_mul]

theorem atOp_adj (h : H.IsHermitian) (f : ℝ → ℝ) : (atOp h f)ᴴ = atOp h f :=
  (resolve_real h _).eq

theorem atOp_one (h : H.IsHermitian) : atOp h 1 = 1 := by
  simp only [atOp,Pi.one_apply,Complex.ofReal_one,resolve_one]

theorem atOp_id (h : H.IsHermitian) : atOp h id = H := resolve_eq h

theorem atOp_power (h : H.IsHermitian) (n : ℕ) : atOp h (fun x => x^n) = H^n := by
  simp only [atOp,Complex.ofReal_pow,← resolve_pow h]

theorem read_mono (h : H.IsHermitian) (hh : H.PosSemidef) (v : Wave X)
    (hle : ∀ x, 0 ≤ x → f x ≤ g x) : read h v f ≤ read h v g := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hle _ (hh.eigenvalues_nonneg i)) (sq_nonneg _)

theorem read_one (h : H.IsHermitian) (v : Wave X) : read h v 1 = mass v := by
  rw [read_op,atOp_one,ev_one,Complex.ofReal_re]

theorem penalty (h : H.IsHermitian) (v : Wave X) (f : ℝ → ℝ) :
    (ev (atOp h f *ᵥ v) H).re = read h v (fun x => f x * x * f x) := by
  rw [ev_post,atOp_adj,read_op]
  congr 2
  rw [← atOp_mul h (fun x => f x * x) f,← atOp_mul h f (fun x => x)]
  rw [show atOp h (fun x => x) = H from atOp_id h]

end XY.Square.Bands
