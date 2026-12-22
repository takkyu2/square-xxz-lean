module

public import XXZ.KickApprox

/-!
# Linearized gain, upper modes, and survival in the optimizing sequence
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

def gain (d : Clock l) (P : Ops l) (i) :=
  (‖P i‖^2-1)/(2*d.s i^2)

def slope (d : Clock l) (P : Ops l) (α : Vecs l) (i) :=
  (mass (P i *ᵥ α i)-1)/(2*d.s i^2)

theorem slope_le {x₁ : ι} (d : Clock l) (P : Ops l) (hu : mass (α x₁) = 1) :
    slope d P α x₁ ≤ gain d P x₁ := by
  apply div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) (by positivity)
  simpa only [hu,mul_one] using mass_bound (α x₁) (P x₁)

theorem expand (v : Wave X) (A B : Op X) (s : ℝ) :
    mass ((A + s • B) *ᵥ v) =
      mass (A *ᵥ v) + 2*s*Pulse.val v (Aᴴ * B) + s^2*mass (B *ᵥ v) := by
  rw [add_mulVec,← Complex.coe_smul,smul_mulVec]
  have hh := congrArg Complex.re (br_self (A *ᵥ v + (s:ℂ) • (B *ᵥ v)))
  rw [add_br,br_add,br_add,br_self,br_self,br_smul,smul_br,br_flip (B *ᵥ v),
    br_adj A, mulVec_mulVec,br_ev,mass_smul] at hh
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.conj_re,
    Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  unfold Pulse.val
  linarith only [hh]

theorem slope_eq (d : Clock l) (n) (P : Ops l) (α : Vecs l) (i) :
    slope d (main d n P) α i =
      Pulse.val (α i) (d.stop n i * P i) + d.s i^2 * mass (P i *ᵥ α i) / 2 -
      (1-mass (d.stop n i *ᵥ α i))/d.s i^2/2 := by
  rw [slope,main,expand,(d.herm n i).eq]
  have := d.pos i
  field_simp
  ring

theorem Jet.read (h : Jet d n P G) (ha : Flat d α) :
    Tendsto (fun i => slope d (main d n P) α i +
      (1-mass (d.stop n i *ᵥ α i))/d.s i^2/2 - G i (α i)) F (𝓝 0) := by
  have he := (ha.left n h.size).add (h.trace _ ha)
  have hm : Bound l (fun i => (P i)ᴴ) := by
    obtain ⟨a,ha⟩ := h.size
    exact ⟨a,ha.mono fun i hi => by dsimp only; rw [← star_eq_conjTranspose,norm_star]; exact hi⟩
  have hv := he.add (((hm.mul h.size).zero ha.unit d.sq0).div_const 2)
  simp only [add_zero,zero_div] at hv
  refine hv.congr fun i => ?_
  rw [slope_eq,val_square]
  ring

theorem Jet.lower (h : Jet d n P G) (ha : Trial d α) :
    Tendsto (fun i => slope d (main d n P) α i - G i (α i)) F (𝓝 0) := by
  have he := (h.read ha.flat).sub ((ha.live n).div_const 2)
  simp only [zero_div,sub_zero] at he
  exact he.congr fun i => by ring

end XY.Square.Kick
