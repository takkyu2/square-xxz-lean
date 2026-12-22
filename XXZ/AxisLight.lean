module

public import XXZ.AxisTag

/-!
# Passing the positive sign of configuration transfers to each period component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Switch

open Finset EasyAxis

variable {L : ℕ} {t K s ε : ℝ} {ω η : State} {X : Type} [Fintype X] {m : Table X}
  {p : Config X → ℝ} {f g : Bool ↪ X}

open Real CellOrder
variable {Y : Type} [Fintype Y] {n : Site 1 → Table Y}

theorem prob_block (n : Site 1 → Table Y) (σ : Config Y) :
    Diag.prob (block 1 n) σ = block 1 (fun j => Diag.prob (n j) σ) := by
  rw [Diag.prob,Diag.entry,block_apply]
  simp only [Diag.prob,Diag.entry,block,Complex.re_sum,Complex.smul_re]

theorem root_block (hn : ∀ j, Rep (n j)) (σ τ : Config Y) :
    block 1 (fun j => affinityAt (Diag.prob (n j)) σ τ) ≤
      affinityAt (Diag.prob (block 1 n)) σ τ := by
  rw [affinityAt,prob_block,prob_block]
  let a := (volume 1)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (volume_pos _).le
  have hp (x : Config Y) (j) : 0 ≤ a * Diag.prob (n j) x := mul_nonneg ha (Diag.nonneg (hn _) _)
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le univ (hp σ) (hp τ))
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  change a * (√(Diag.prob (n j) σ) * √(Diag.prob (n j) τ)) =
    √(a * Diag.prob (n j) σ) * √(a * Diag.prob (n j) τ)
  rw [sqrt_mul ha,sqrt_mul ha,mul_mul_mul_comm,mul_self_sqrt ha]

theorem norm_block_entry (hn : ∀ j, Rep (n j)) (f : X ↪ Y) (a b : Config X) :
    block 1 (fun j => ‖Diag.entry (pull f (n j)) a b‖) ≤
      (Diag.entry (pull f (root (Diag.prob (block 1 n)))) a b).re := by
  refine (block_le 1 (fun j => slice_dominates (hn j) f a b)).trans ?_
  simp only [slice_affinity,Complex.ofReal_re]
  rw [← block_sum (fun j u => affinityAt (Diag.prob (n j)) (glue f u a) (glue f u b))]
  exact sum_le_sum fun _ _ => root_block hn _ _

theorem sign_error (hn : ∀ j, Rep (n j)) (f : X ↪ Y) (a b : Config X) :
    ‖Diag.entry (pull f (n 0)) a b‖ - (Diag.entry (pull f (n 0)) a b).re ≤
      volume 1 * ((Diag.entry (pull f (root (Diag.prob (block 1 n)))) a b).re -
        (Diag.entry (pull f (block 1 n)) a b).re) := by
  let z (j) := Diag.entry (pull f (n j)) a b
  have he : (Diag.entry (pull f (block 1 n)) a b).re = block 1 (fun j => (z j).re) := by
    rw [Diag.entry,pull_apply,block_apply]
    simp only [Diag.entry,pull_apply,z,block,Complex.re_sum,Complex.smul_re]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (norm_block_entry hn f a b) le_rfl) (volume_pos 1).le)
  rw [block_formula,block_formula,← sub_div,mul_div_cancel₀ _ (volume_pos _).ne',← sum_sub_distrib]
  exact single_le_sum (f := fun j => ‖z j‖ - (z j).re)
    (fun _ _ => sub_nonneg.mpr (Complex.re_le_norm _)) (mem_univ 0)

end XY.Square.Switch
