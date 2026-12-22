module

public import XXZ.BandsCost

/-!
# Uniform pointwise bounds on positive moments through order five
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso
open scoped Matrix.Norms.L2Operator
open Strand
open SwapTail

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}
  {n m : ℕ} {A B : Op (Site L)} {s : Finset (Site L)}

theorem odd_cap (hl : Even (L+3)) (hk : 0 ≤ K) (hu : K ≤ 2)
    (hg : Ground (1/2) K (2*K) L ψ) (p : Site L) (q : Bool) (ho : Odd (n+m)) :
    spectrum hg q p (fun x => x^(n+m)) ≤ (2*((n:ℝ)+m)+1)^2 * (cost n * cost m) := by
  let F := fun i => (tone p i).re * two hg q (fun x => x^(n+m)) 0 i
  have eq : ∑ i ∈ around (n+m) 0, F i = ∑ i, F i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact mul_eq_zero_of_right _ (odd_zero hg q ho (mt mem_around.mpr hi))
  rw [fourier hl (by norm_num) hg (power _)]
  change ∑ i, F i ≤ _
  rw [← eq]
  calc
    _ ≤ ∑ _ ∈ around (n+m) (0 : Site L), cost n * cost m := by
      refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
      unfold F
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans (norm_tone p i).le)).trans
      rw [product]
      exact (ev_bound_norm hg.1 _).trans (((pack_chain hk hu q _ n).adj.mul
        (pack_chain hk hu q _ m)).le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold cost; positivity)
      exact_mod_cast around_card (n+m) (0 : Site L)

theorem blended_mono (hg : Ground t K (2*K) L ψ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (p : Site L) (h : ∀ x, 0 ≤ x → f x ≤ g x) :
    blended hg a p f ≤ blended hg a p g :=
  add_le_add (mul_le_mul_of_nonneg_left (spectrum_nonneg hg false p h) (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left (spectrum_nonneg hg true p h) ha.1)

theorem blended_pos (hg : Ground t K (2*K) L ψ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (p : Site L) (h : ∀ x, 0 ≤ x → 0 ≤ f x) : 0 ≤ blended hg a p f := by
  rw [← map_zero (blended hg a p)]
  exact blended_mono hg ha p h

theorem mixed_cap (hl : Even (L+3)) (hk : 0 ≤ K) (hu : K ≤ 2)
    (hg : Ground (1/2) K (2*K) L ψ) (p : Site L) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (ho : Odd (n+m)) :
    blended hg a p (fun x => x^(n+m)) ≤ (2*((n:ℝ)+m)+1)^2 * (cost n * cost m) := by
  rw [blended,mix_apply]
  linarith only [mul_le_mul_of_nonneg_left (odd_cap hl hk hu hg p false ho) (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left (odd_cap hl hk hu hg p true ho) ha.1]

structure Limits (w : Law) : Prop where
  first : w (fun x => x^1) ≤ 18
  third : w (fun x => x^3) ≤ 12544
  fifth : w (fun x => x^5) ≤ 11894784

theorem limits (hl : Even (L+3)) (hk : 0 ≤ K) (hu : K ≤ 2)
    (hg : Ground (1/2) K (2*K) L ψ) (p : Site L) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Limits (blended hg a p) := by
  constructor
  · convert mixed_cap (n:=0) (m:=1) hl hk hu hg p ha (by norm_num) using 1
    norm_num [cost,Nat.factorial]
  · convert mixed_cap (n:=1) (m:=2) hl hk hu hg p ha (by norm_num) using 1
    norm_num [cost,Nat.factorial]
  · convert mixed_cap (n:=2) (m:=3) hl hk hu hg p ha (by norm_num) using 1
    norm_num [cost,Nat.factorial]

end XY.Square.Bands
