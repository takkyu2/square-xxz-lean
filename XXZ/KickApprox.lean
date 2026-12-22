module

public import XXZ.KickSum

/-!
# Extracting the effective observable from a compressed insertion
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

def diff (d : Clock l) (n : ℕ) (P : Ops l) : Ops l :=
  fun i => (d.s i ^ 2)⁻¹ • (P i - d.stop n i)

theorem main_diff (d : Clock l) (n : ℕ) (P : Ops l) :
    main d n (diff d n P) = P := by
  funext i
  rw [main,diff,smul_inv_smul₀ (sq_pos_of_pos (d.pos i)).ne',add_sub_cancel]

theorem close_jet (h : Jet d n P G)
    (he : Tendsto (fun i => ‖Q i - P i‖) F (𝓝 0)) : Jet d n Q G := by
  obtain ⟨a,ha⟩ := h.size
  refine ⟨⟨1+a,?_⟩,?_⟩
  · filter_upwards [ha,he.eventually (ge_mem_nhds zero_lt_one)] with i hi hj
    exact (norm_le_norm_sub_add ..).trans (add_le_add hj hi)
  intro α hu
  have hh : Tendsto (fun i => Pulse.val (α i) (Q i) - Pulse.val (α i) (P i)) F (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hu.unit] with i hi
    simpa only [val_sub,Real.norm_eq_abs,hi,mul_one] using val_abs (α i) (Q i - P i)
  simpa only [sub_add_sub_cancel,add_zero] using hh.add (h.trace _ hu)

theorem approx (h : Jet d n P G) (he : Tendsto r₁ F (𝓝 0))
    (hu : ∀ᶠ i in F, ‖Q i - d.stop n i - (d.s i^2) • P i‖ ≤ r₁ i * d.s i^2) :
    Jet d n (diff d n Q) G := by
  apply close_jet h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hu] with i hi
  have hp := sq_pos_of_pos (d.pos i)
  have ht := mul_le_mul_of_nonneg_left hi (inv_pos.mpr hp).le
  rw [← Real.norm_of_nonneg (inv_pos.mpr hp).le,← norm_smul,smul_sub,inv_smul_smul₀ hp.ne',
    Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one] at ht
  exact ht

theorem compress (h : Bound l P) (d : Clock l) (n : ℕ) :
    Jet d n (fun i => d.stop 1 i * P i * d.stop 1 i) (fun i v => Pulse.val v (P i)) := by
  refine ⟨((stop_bound d 1).mul h).mul (stop_bound d 1),?_⟩
  intro α hu
  have he := (hu.right 1 ((stop_bound d 1).mul h)).add (hu.left 1 h)
  simpa only [sub_add_sub_cancel,add_zero] using he

theorem code_of_expansion (hp : Bound l P) (hs : ∀ᶠ i in F, Stable (Q i))
    (he : Tendsto r₁ F (𝓝 0)) (hu : ∀ᶠ i in F,
      ‖Q i - (d.stop 1 i)^2 - (d.s i^2) • (d.stop 1 i * P i * d.stop 1 i)‖ ≤ r₁ i * d.s i^2) :
    Code d (fun i v => Pulse.val v (P i)) := by
  have hf := approx (Q:=Q) (compress hp d 2) he (by simpa only [d.pow 2] using hu)
  exact ⟨2,_,by decide,hf,by rw [main_diff]; exact hs⟩

end XY.Square.Kick
