module

public import XXZ.AimFlat

/-!
# All soft states have the same imaginary spin component at fixed sites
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

theorem still_bound (h : Soft l α) (hu : ∀ᶠ a in F, mass (α a) = 1)
    (ht : 0 < p.1) (hm : 0 < half p) (ha : Agree p.1 p.2.1 p.2.2) (i j : Cell) (t : ℝ) :
    ∀ᶠ a in F, t * (Faint.read l α i a - Faint.read l α j a) < 6 := by
  by_contra hn
  let D := {a | ¬t * (Faint.read l α i a - Faint.read l α j a) < 6}
  have hf : ∃ᶠ a in F, a ∈ D := by
    exact not_eventually.mp hn
  let R := F ⊓ 𝓟 D
  have : R.NeBot := frequently_iff_neBot.mp hf
  have hr : Tendsto id R F := tendsto_id.mono_left inf_le_left
  obtain ⟨U,hU,hg⟩ := vanish (l.pulled hr) ht hm ha i j
  have hc : ∀ᶠ a in rounds R, (a.1:ℝ) * cost (l.z a.2) (α a.2) < 1 := by
    rw [rounds,eventually_curry_iff]
    refine Eventually.of_forall fun n => ?_
    have he := (h.zero.comp hr).const_mul (n:ℝ)
    rw [mul_zero] at he
    exact he.eventually (gt_mem_nhds zero_lt_one)
  have hd : ∀ᶠ a in R, a ∈ D := eventually_mem_set.mpr
    (show D ∈ R from mem_inf_of_right (mem_principal_self D))
  have hs := ((first R).mono_left hU)
  obtain ⟨a,hb,hc,hz,hu,hd⟩ := ((hg t).eventually (gt_mem_nhds zero_lt_one) |>.and
    ((hc.filter_mono hU).and ((hs.eventually (hr.eventually l.zone)).and
      ((hs.eventually (hr.eventually hu)).and (hs.eventually hd))))).exists
  let P := pins i j (l.L a.2) a.1
  have he := value_ge hz (Nat.cast_nonneg a.1) P t hu
  have hl := (abs_le.mp (stack_bound P hu)).1
  have hp := value_bound hz (Nat.cast_nonneg a.1) P 0
  rw [abs_zero,mul_zero,add_zero] at hp
  change P.value (l.z a.2) a.1 t - P.value (l.z a.2) a.1 0 < 1 at hb
  change ¬ t * (Faint.read l α i a.2 - Faint.read l α j a.2) < 6 at hd
  have heq : P.delta (α a.2) = 2*(Faint.read l α i a.2 - Faint.read l α j a.2) := by
    rw [mul_sub]; rfl
  simp only [id_eq,Marks.score,heq] at he hl hp
  exact hd (by linarith only [hl,hb,hp,he,hc])

theorem still (h : Soft l α) (hu : ∀ᶠ a in F, mass (α a) = 1)
    (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) (i j : Cell) :
    Tendsto (fun a => Faint.read l α i a - Faint.read l α j a) F (𝓝 0) := by
  rcases (show 0 ≤ magnetization p from M_nonneg ..).eq_or_lt with hz|hm
  · simpa using (no_shade h hu ht hz.symm i).sub (no_shade h hu ht hz.symm j)
  have hm' : 0 < half p := half_pos hm
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [still_bound h hu ht hm' ha i j (6/ε),
    still_bound h hu ht hm' ha j i (6/ε)] with a hx hy
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [div_mul_eq_mul_div,div_lt_iff₀ he] at hx hy
  constructor <;> linarith only [hx,hy]

end XY.Square.Aim
