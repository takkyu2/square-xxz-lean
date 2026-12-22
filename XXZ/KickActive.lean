module

public import XXZ.KickApprox

/-!
# Both transverse directions with opposite signs for the high-energy contribution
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

def Active (A : Op X) : Prop := ∀ s : ℝ, Ready (s • A) ∧ Ready (s • Aᴴ)

theorem Active.exp (h : Active A) (s : ℝ) : Stable (NormedSpace.exp (s • A)) := by
  obtain ⟨ha,hb⟩ := h s
  refine ⟨by simpa using ha.good zero_le_one,?_⟩
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial]
  simpa using hb.good zero_le_one

theorem Active.add (h : Active A) (g : Active B) : Active (A+B) := by
  intro s
  rw [smul_add,conjTranspose_add,smul_add]
  exact ⟨(h s).1.add (g s).1,(h s).2.add (g s).2⟩

theorem Active.scale (h : Active A) (r : ℝ) : Active (r • A) := by
  intro s
  rw [smul_smul,conjTranspose_smul,star_trivial,smul_smul]
  exact h _

theorem Active.sub (h : Active A) (g : Active B) : Active (A-B) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

theorem Active.pulse (h : Active A) (hu : Stable U) (hv : Stable V) (s : ℝ) :
    Stable (pulse U (s • A) V) := by
  rw [Kick.pulse,← neg_smul]
  exact (hu.mul (((h.exp _).mul hv).mul (h.exp _))).mul hu

theorem active_x (x : X) : Active (pauliX x) := by
  intro s
  have he : (pauliX x)ᴴ = pauliX x := by
    simp [pauliX,ladder_adj,add_comm]
  rw [he,and_self]
  intro t _
  simp only [pauliX,smul_add,← Complex.coe_smul,smul_smul,basis_add]
  exact (destroy_gen _ (by simp)).add (create_gen _ (by simp))

theorem active_w (x : X) : Active (Complex.I • W x) := by
  intro s
  rw [conjTranspose_smul,(W_h x).eq,Complex.star_def,Complex.conj_I,← Complex.coe_smul,
    smul_smul,← Complex.coe_smul,smul_smul]
  exact ⟨(probe_W x).ready (by simp),(probe_W x).ready (by simp)⟩

theorem response_bound (h : Bound l P) (d : Clock l) :
    Bound l (fun i => response (P i) (d.fast i)) := by
  have hh : Bound l (fun i => 1 - d.fast i) := by
    refine ⟨1+1,Eventually.of_forall fun i =>
      (norm_sub_le ..).trans (add_le_add (norm_one.le) (d.fast_norm i))⟩
  exact (h.mul hh).mul h

theorem code_pulse (d : Clock l) (h : Bound l P) (ha : ∀ᶠ i in F, Active (P i)) :
    Code d (fun i v => Pulse.val v (response (P i) (d.fast i))) := by
  obtain ⟨a,_,hp⟩ := h.pos
  let Q := fun i => pulse (d.stop 1 i) (d.s i • P i) (d.fast i)
  have he := d.zero.const_mul (2*(2*a)^3+4)
  rw [mul_zero] at he
  apply code_of_expansion (response_bound h d) (Q:=Q) _ he
  · have hu := (d.zero.const_mul 2).mul_const a
    rw [mul_zero,zero_mul] at hu
    filter_upwards [hp,hu.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi hj
    have hh := d.short i
    exact (pulse_estimate (d.norm 1 i) (d.fast_norm i) hi (d.pos i).le hj hh.1 hh.2).trans_eq (by ring)
  filter_upwards [ha,d.stable 1,d.fast_stable] with i hi hj hk
  exact hi.pulse hj hk _

end XY.Square.Kick
