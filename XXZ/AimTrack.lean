module

public import XXZ.AimHigh
public import XXZ.AimCap

/-!
# Near-optimality at small tilt forces local saturation of the modulus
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

structure Track (l : Road F p) (i j : Cell) (N : ι → ℕ) (T : ι → ℝ) (α : Vecs l) : Prop where
  far : Tendsto N F atTop
  zero : Tendsto T F (𝓝 0)
  high : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in F, totalWeight (N a) * magnetization p - ε ≤
    funval i j (l.z a) (l.L a) (N a) 0
  unit : ∀ᶠ a in F, mass (α a) = 1
  opt : ∀ᶠ a in F, funval i j (l.z a) (l.L a) (N a) (T a) =
    (pins i j (l.L a) (N a)).score (l.z a) (N a) (T a) (α a)

theorem Track.bloom (h : Track l i j N T α) (ht : 0 < p.1)
    (hs : Soft l (fun a => modulus (α a))) : Bloom l (fun a => modulus (α a)) := by
  have hu : ∀ᶠ a in F, mass (modulus (α a)) = 1 := by simpa only [mass_modulus] using h.unit
  refine ⟨fun x => ⟨hs,hu,?_⟩,Eventually.of_forall fun _ => plain_modulus _⟩
  obtain ⟨k,rfl⟩ := covers x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hw := weight_pos k
  let d := min ε (weight k * ε / 8)
  have hd : 0 < d := by unfold d; positivity
  have hl : d ≤ ε := min_le_left ..
  have hr : d ≤ weight k * ε / 8 := min_le_right ..
  have hz := h.zero.abs
  rw [abs_zero] at hz
  filter_upwards [h.far.eventually (eventually_gt_atTop k),h.high d hd,h.unit,h.opt,l.zone,
    cap_light hs hu ht hd,hz.eventually (ge_mem_nhds hd)] with a hk ha ha' ho hv hh hb
  let P := pins i j (l.L a) (N a)
  have hg : P.value (l.z a) (N a) 0 ≤ P.score (l.z a) (N a) (T a) (α a) :=
    (value_min hv (Nat.cast_nonneg _) P _).trans_eq ho
  have hm := defect_bound hg (Nat.cast_nonneg _) ha' hh (show k < P.n from hk)
  change totalWeight P.n * magnetization p - d ≤ P.value (l.z a) (N a) 0 at ha
  have hh' : magnetization p - 2*ε < light (modulus (α a)) (P.point k) := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith only [hm,ha,mul_le_mul_of_nonneg_right (total_mem P.n).2 hd.le,
      show |T a| ≤ d from hb,mul_pos hw hd,hr,hd]
  have hu' := hh (P.point k)
  rw [Real.dist_eq,abs_lt,half]
  change -ε < (ev (modulus (α a)) (ladder (P.point k) false)).re - magnetization p / 2 ∧
    (ev (modulus (α a)) (ladder (P.point k) false)).re - magnetization p / 2 < ε
  unfold light at hu' hh'
  constructor <;> linarith only [hl,he,hh',hu']

end XY.Square.Aim
