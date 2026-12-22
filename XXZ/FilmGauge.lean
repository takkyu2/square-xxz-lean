module

public import XXZ.FilmSerial

/-!
# Accumulated rounding errors in dual transfer norms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Mat d} {ρ : Bool → Mat d}


def fee (n : ℕ) : ℝ := (2^n-1)/10^22

structure Gauge (e : Bool) (n : ℕ) (X Y : Mat d) : Prop where
  norm : size e X (2^n)
  err : size e (Y-X) (fee n)

omit [DecidableEq d] in
theorem Gauge.zero {e : Bool} {X : Mat d} (h : size e X 1) : Gauge e 0 X X := by
  exact ⟨by simpa using h,by simpa [fee] using size.zero (d := d) e⟩

omit [DecidableEq X] [DecidableEq d] in
theorem Gauge.advance {e : Bool} {Y Z W : Mat d} {T U : X → Mat d} (h : Gauge e n Y Z)
    (ht : Capacity T 2) (hu : Capacity U 2)
    (he : size e (W - Strip.Transfer.shift e T U Z) (1/10^22)) :
    Gauge e (n+1) (Strip.Transfer.shift e T U Y) W := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  refine ⟨by simpa only [pow_succ'] using h.norm.shift h2 ht hu,?_⟩
  convert h.err.update h2 ht hu he using 1
  unfold fee
  ring

omit [DecidableEq d] in
theorem Gauge.pair {A B C D : Mat d} (hn : n ≤ 4) (hm : m ≤ 4)
    (h : Gauge true n A B) (g : Gauge false m C D) :
    |Strip.Transfer.inner B D - Strip.Transfer.inner A C| ≤ 1/10^18 := by
  have hs (k : ℕ) (hk : k ≤ 4) : (2:ℝ)^k ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num)
  have hf (k : ℕ) (hk : k ≤ 4) : fee k ≤ 1/10^20 := by
    unfold fee
    linarith only [hs k hk]
  have H : Prices (B-A) (1/10^20) := Prices.mono h.err (hf n hn)
  have G : Tests (D-C) (1/10^20) := Tests.mono g.err (hf m hm)
  have HA : Prices A 16 := Prices.mono h.norm (hs n hn)
  have HD : Tests D 17 := by
    have hu := G.add (Tests.mono g.norm (hs m hm))
    rw [sub_add_cancel] at hu
    exact hu.mono (by norm_num)
  have he : Strip.Transfer.inner B D - Strip.Transfer.inner A C =
      Strip.Transfer.inner (B-A) D + Strip.Transfer.inner A (D-C) := by
    simp only [Strip.Transfer.inner,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (H.2 _ _ HD) (HA.2 _ _ G)).trans (by norm_num))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq d] in
theorem shift_rename (e : Bool) (ι : X ≃ Y) (T U : Y → Mat d) (Z : Mat d) :
    Strip.Transfer.shift e (T ∘ ι) (U ∘ ι) Z = Strip.Transfer.shift e T U Z := by
  cases e
  · exact receive_rename ι T U Z
  · exact send_rename ι T U Z

omit [DecidableEq X] [DecidableEq d] in
theorem cap_select {T : X → Mat d} {b : ℝ} (h : Capacity T b) (hb : b ≤ 2) :
    Capacity T 2 := by
  exact fun u => (h u).trans (mul_le_mul_of_nonneg_right hb (energy_pos u))

theorem Good.capacity {p : Bool → d → ℝ} (h : Good V p) (s : Bool) :
    Capacity (V s) 2 := by
  obtain ⟨_,hc⟩ := h s
  exact cap_select (cap_of_defect hc.defect) (by norm_num)

theorem Good.prior {p : Bool → d → ℝ} (h : Good V p) (s : Bool) :
    Prices (diagonal (p s)) 1 ∧ (diagonal (p s)).PosSemidef := by
  obtain ⟨_,hc⟩ := h s
  refine ⟨Prices.diag (fun i => ?_) ?_,hc.input⟩
  · simpa using (show 0 ≤ diagonal (p s) i i from hc.input.diag_nonneg)
  · simpa using hc.unitIn

omit [DecidableEq d] in
theorem cap_hit {t : Col w → Mat d} (h : Capacity t 2) (a : Axis) (i : Fin w) :
    Capacity (hit a i t) 2 := by
  have hi := h.restrict (show Function.Injective (alter a i) from
    (show Function.Involutive (alter a i) from alter_alter a i).injective)
  intro u
  apply le_trans _ (hi u)
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  simp only [hit,signAt]
  split <;> simp [energy,Matrix.neg_mulVec]

omit [DecidableEq d] in
theorem cap_shown {t : Col w → Mat d} (h : Capacity t 2) (b x : Bool) :
    Capacity (shown b x t) 2 := by
  refine h.restrict (a := peek b x) ?_
  intro u v e
  cases b <;> simpa [peek,Prod.ext_iff] using e

end SquareBand.Film
