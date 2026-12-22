module

public import XXZ.PinPane

/-!
# The full Fock generator at zero total excess
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}

def vector (p : Parameters) (L : ℕ) := (exists_ground p.1 p.2.1 p.2.2 L).choose

theorem ground (p : Parameters) (L : ℕ) :
    Ground p.1 p.2.1 p.2.2 L (vector p L) :=
  (exists_ground p.1 p.2.1 p.2.2 L).choose_spec

def bottom (p : Parameters) (L : ℕ) := energy p.1 p.2.1 p.2.2 L (vector p L)

theorem bottom_eq (p : Parameters) (L : ℕ) :
    bottom p L = -boxPressure p.1 p.2.1 p.2.2 L * volume L := by
  rw [(ground p L).pressure,← neg_div,neg_neg,div_mul_cancel₀ _ (volume_pos L).ne']
  rfl

def gen (p : Parameters) (L : ℕ) : Op (Site L) :=
  -(hamiltonian p.1 p.2.1 p.2.2 L) + (bottom p L : ℂ) • 1

theorem gen_ev (p : Parameters) (hv : mass v = 1) :
    (ev v (gen p L)).re = bottom p L - energy p.1 p.2.1 p.2.2 L v := by
  rw [gen,ev_add,← neg_one_smul ℂ,ev_smul,neg_one_mul,ev_smul,ev_one,hv,Complex.ofReal_one,
    mul_one,Complex.add_re,Complex.neg_re,Complex.ofReal_re,add_comm,sub_eq_add_neg]
  rfl

theorem gen_base (hp : Zone p.1 p.2.1) (L : ℕ) : Base (gen p L) := by
  have hh : (gen p L).IsHermitian :=
    (hamiltonian_hermitian ..).neg.add (by simp [IsHermitian])
  refine ⟨hh,?_,?_⟩
  · intro s hs
    have hu := Disk.field_gen hp.pos.le hp.bound p.2.2 0 hs L
    simp only [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero] at hu
    rw [gen,smul_add,smul_neg,← neg_smul,smul_smul,Disk.basis_add,Disk.basis_smul _ 1,Disk.basis_one]
    exact hu.add (Disk.scalar_gen _)
  have hg := ground p L
  apply le_antisymm
  · exact peak_le hh fun v hv => by rw [gen_ev p hv]; exact sub_nonpos.mpr (hg.2 v hv)
  have he := (peak_spec hh).1 _ hg.1
  rwa [gen_ev p hg.1,bottom,sub_self] at he

theorem gen_nonpos (p : Parameters) (hv : mass v = 1) :
    (ev v (gen p L)).re ≤ 0 := by
  rw [gen_ev p hv]
  exact sub_nonpos.mpr ((ground p L).2 _ hv)

end XY.Square.Pin
