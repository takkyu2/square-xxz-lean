module

public import XXZ.AimTrack

/-!
# The amplified states make the scaled gain vanish
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}
variable {N K₁ : ι → ℕ} {T : ι → ℝ}

def invNat (n : ℕ) : ℝ := (n:ℝ)⁻¹

theorem inv_small : Tendsto invNat atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
  tendsto_natCast_atTop_atTop

def amplifyAll (α : Vecs l) (K₁ : ι → ℕ) : Vecs l := fun a => amplify (α a) (K₁ a)

theorem Track.soft (h : Track l i j N T α)
    (ht : Tendsto (fun a => (1+(K₁ a:ℝ)^2) * (6/(N a:ℝ))) F (𝓝 0)) :
    Soft l (amplifyAll (l:=l) α K₁) := by
  refine ⟨⟨1,h.unit.mono fun a ha => by rw [amplifyAll,amp_mass,ha]⟩,
    squeeze_zero' (Eventually.of_forall fun _ => cost_nn ..) ?_ ht⟩
  have hz := h.zero.abs
  rw [abs_zero] at hz
  filter_upwards [h.far.eventually (eventually_gt_atTop 0),h.opt,l.zone,h.unit,
    hz.eventually (ge_mem_nhds zero_lt_one)] with a ha ho hv hu hb
  let P := pins i j (l.L a) (N a)
  have he := value_nn hv (Nat.cast_nonneg (N a)) P (T a)
  have hs := score_le (l.z a) (N a) (T a) P hu
  change P.value (l.z a) (N a) (T a) = _ at ho
  rw [← show P.value (l.z a) (N a) (T a) = P.score _ _ _ _ from ho] at hs
  refine (amplified_cost hv.pos.le (α a) (K₁ a)).trans (mul_le_mul_of_nonneg_left ?_
    (by positivity))
  rw [le_div_iff₀ (by positivity : 0 < (N a:ℝ))]
  linarith only [hs,he,show |T a| ≤ 1 from hb]

theorem Track.output (h : Track l i j N (fun a => invNat (K₁ a)) α)
    (ht : 0 < p.1) (hm : 0 < half p)
    (hs : Soft l (amplifyAll (l:=l) α K₁)) :
    Tendsto (fun a => (pins i j (l.L a) (N a)).delta (amplify (α a) (K₁ a))) F (𝓝 0) := by
  have ha : Bloom l (fun a => modulus (amplifyAll (l:=l) α K₁ a)) := by
    have hu := hs.abs
    simp only [amplifyAll,amp_mod] at hu ⊢
    exact h.bloom ht hu
  have hh := (hs.phase ht hm ha i j).const_mul 2
  rw [mul_zero] at hh
  simpa only [Marks.delta,shade,← mul_sub,amplifyAll,Faint.read,pins,Road.loc] using hh

end XY.Square.Aim
