module

public import XXZ.StrandPack

/-!
# Commuting an average past a bounded local expansion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

theorem Pack.mean {F : J → Op X} (h : ∀ j, Pack X n a (F j)) :
    Pack X n a ((↑(pop J)⁻¹:ℂ) • ∑ j, F j) := by
  have hh := Pack.scale (↑(pop J)⁻¹:ℂ) (Pack.sum (s:=univ) fun i _ => h i)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pop_pos _)),card_univ,
    show (Fintype.card J:ℝ) = pop J from rfl,inv_mul_cancel_left₀ (pop_pos _).ne'] at hh
  exact hh

theorem ladder_pack (x : X) (d : Bool) : Pack X 1 1 (ladder x d) := by
  refine .atom {x} (by simp) ?_ (ladder_op_norm ..)
  intro y hy b
  exact ladder_commute (by simpa using hy) b d

theorem sample_pack (f : J → X) (d : Bool) : Pack X 1 1 (Cloud.sample f d) :=
  Pack.mean (F:=fun j => ladder (f j) d) (fun _ => ladder_pack ..)

theorem OnSites.single {s : Finset X} (h : OnSites s A) {x : X} (hx : x ∈ s) (d : Bool) :
    OnSites s (adOp (ladder x d) A) := by
  intro y hy b
  have h₁ : Commute (ladder y b) (ladder x d) :=
    ladder_commute (show y ≠ x from fun e => hy (e.symm ▸ hx)) b d
  exact (h₁.mul_right (h _ hy b)).sub_right ((h _ hy b).mul_right h₁)

theorem OnSites.average {s : Finset X} (h : OnSites s A) (hs : s.card ≤ n) (ha : ‖A‖ ≤ a)
    {f : J → X} (hf : Function.Injective f) (d : Bool) :
    Pack X n ((2*n/pop J)*a) (adOp (Cloud.sample f d) A) := by
  let t := univ.filter (fun i => f i ∈ s)
  have ht : t.card ≤ n := by
    rw [← card_image_of_injective _ hf]
    apply le_trans _ hs
    refine card_le_card ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have he : ∑ j, adOp (ladder (f j) d) A = ∑ j ∈ t, adOp (ladder (f j) d) A := by
    symm
    apply sum_subset (subset_univ t)
    intro j hj hn
    rw [adOp,(h (f j) (fun he => hn (mem_filter.mpr ⟨hj,he⟩)) d).eq,sub_self]
  rw [Cloud.sample,smul_ad,collective,sum_ad,he]
  have hx : ∀ j ∈ t, Pack X n (2*a) (adOp (ladder (f j) d) A) :=
    fun _ hj => .atom s hs (h.single (mem_filter.mp hj).2 _)
      ((Tower.ladder_comm ..).trans (mul_le_mul_of_nonneg_left ha (by norm_num)))
  apply (Pack.scale _ (Pack.sum hx)).bound
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pop_pos _))]
  have h₁ : (t.card:ℝ) ≤ n := by exact_mod_cast ht
  have h₂ := (norm_nonneg _).trans ha
  have h₃ := pop_pos J
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (inv_nonneg.mpr h₃.le)).trans_eq (by ring)

theorem Pack.average (h : Pack X n a A) {f : J → X} (hf : Function.Injective f) (d : Bool) :
    Pack X n ((2*n/pop J)*a) (adOp (Cloud.sample f d) A) := by
  induction h with
  | atom _ hs h ha => exact h.average hs ha hf d
  | add _ _ hh hg => rw [ad_linear,mul_add]; exact hh.add hg
  | scale _ _ ih => rw [ad_smul,mul_left_comm]; exact .scale _ ih
  | bound _ hh ih =>
    have h₁ := pop_pos J
    exact ih.bound (mul_le_mul_of_nonneg_left hh (by positivity))

end XY.Square.Strand
