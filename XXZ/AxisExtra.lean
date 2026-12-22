module

public import XXZ.AxisBudget

/-!
# Comparison of anomalous bonds under a mixture of swaps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Switch

open Finset EasyAxis

variable {L : ℕ} {t K s ε : ℝ} {ω η : State} {X : Type} [Fintype X] {m : Table X}
  {p : Config X → ℝ} {f g : Bool ↪ X}

theorem word_root (hm : m ∈ ensembles X) (w : Word X) :
    (m w).re ≤ (root (Diag.prob m) w).re := by
  have ha : Rep m := ensemble_family hm
  have hb : Rep (root (Diag.prob m)) := ensemble_family (root_mem (prob_law hm))
  rw [← ha.word,← hb.word,moment,moment,Complex.re_sum,Complex.re_sum]
  apply sum_le_sum
  intro σ _
  rw [Complex.re_sum,Complex.re_sum]
  apply sum_le_sum
  intro τ _
  rcases word_binary w σ τ with he | he
  · simp only [he,zero_mul,le_refl]
  rw [he,one_mul,one_mul]
  change (Diag.entry m σ τ).re ≤ (Diag.entry (root (Diag.prob m)) σ τ).re
  rw [root_entry,Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans (entry_bound ha _ _)

theorem extra_le (hm : m ∈ ensembles X) (g : Bool ↪ X) :
    extra m g ≤ extra (root (Diag.prob m)) g := word_root hm _

theorem extra_abs (hp : ProbLaw p) (g : Bool ↪ X) : |extra (root p) g| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (ensemble_bound (root_mem hp) _)

variable [DecidableEq X]

theorem switched_law (hp : ProbLaw p) (f : Bool ↪ X) : ProbLaw (p ∘ swap f) :=
  ⟨fun _ => hp.nonneg _, (Equiv.sum_comp (swap f) p).trans hp.mass⟩

theorem extra_blend (hp : ProbLaw p) (he : ε ∈ Set.Icc (0:ℝ) 1) (f g : Bool ↪ X) :
    (1-ε)*extra (root p) g + ε*extra (root (p ∘ swap f)) g ≤
      extra (root (blend ε p f)) g := by
  let n := (1-ε) • root p + ε • root (p ∘ swap f)
  have hq := switched_law hp f
  have hn : n ∈ ensembles X :=
    convex_closedConvexHull (root_mem hp) (root_mem hq) (sub_nonneg.mpr he.2) he.1 (by ring)
  have hi : Diag.prob n = blend ε p f := by
    funext σ
    have hb : Diag.prob n σ = (1-ε) * Diag.prob (root p) σ +
        ε * Diag.prob (root (p ∘ swap f)) σ := by
      simp only [n,Diag.prob,Diag.entry,Pi.add_apply,Pi.smul_apply,Complex.add_re,
        Complex.smul_re,smul_eq_mul]
    rw [hb,prob_root hp,prob_root hq]
    rfl
  have hu := extra_le hn g
  rw [hi] at hu
  simpa only [extra,double,n,Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.smul_re,smul_eq_mul] using hu

theorem extra_fixed (hd : Apart f g) (p : Config X → ℝ) :
    extra (root (p ∘ swap f)) g = extra (root p) g := by
  let e := Equiv.swap (f false) (f true)
  have hv (i) : e (g i) = g i := Equiv.swap_apply_of_ne_of_ne (hd.symm _ _) (hd.symm _ _)
  have hm := move_moment e (rootWave p) [(g false,false),(g true,false)]
  simp only [relabel_cons,relabel_nil,hv] at hm
  exact congrArg Complex.re hm

theorem extra_contact (hp : ProbLaw p) (he : ε ∈ Set.Icc (0:ℝ) 1) (f g : Bool ↪ X) :
    extra (root p) g - 2*ε*XY.contact f g ≤ extra (root (blend ε p f)) g := by
  have h := extra_blend hp he f g
  by_cases hd : Apart f g
  · rw [extra_fixed hd] at h
    linarith only [h,mul_nonneg he.1 (contact_nonneg f g)]
  have hl := (abs_le.mp (extra_abs (switched_law hp f) g)).1
  have hr := (abs_le.mp (extra_abs hp g)).2
  linarith only [h,mul_le_mul_of_nonneg_left hl he.1,mul_le_mul_of_nonneg_left hr he.1,
    mul_le_mul_of_nonneg_left (contact_ge hd) he.1]

end XY.Square.Switch
