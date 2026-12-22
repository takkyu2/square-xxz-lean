module

public import XXZ.SeedMass

/-!
# A uniform power-law heat bound before removing the auxiliary source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Seed

open Finset Matrix Selection Pulse.Iso Three Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {u : Wave (Site q.L)} {f : Site q.L → ℝ}

theorem Cost.box_time (hc : Cost q D C) (hq : PureField q) (hh : q.h ≤ 1) (hr : Zone t K)
    (hs : 1 ≤ (2:ℝ)^N*q.h) (hw : 2^N ≤ q.L) (hn : r ≤ N)
    (ht : (2:ℝ)^(4*r) ≤ s) : value q s ≤ (24*C+D)/(2:ℝ)^r := by
  let n := 2^r
  have hp : 0 < n := by unfold n; positivity
  have hv : (n:ℝ)^4 ≤ s := by unfold n; push_cast; rwa [← pow_mul,Nat.mul_comm]
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hv
  have hd := hc.one
  let f := point (0:Site q.L)
  have he : (ev (Decay.hot q s) q.H).re ≤ D*(1/(n:ℝ)^2)/(n:ℝ)^2 := by
    apply (Decay.hot_energy hq hr hsp).trans
    calc
      _ ≤ 1/(n:ℝ)^4 := one_div_le_one_div_of_le (by positivity) hv
      _ ≤ D/(n:ℝ)^4 := by gcongr
      _ = _ := by ring
  have hf : (1/(n:ℝ)^2)*∑ i, (f i)^2 ≤ 1/(n:ℝ)^2 := by
    simp [f,point]
  have hu := hc.move (by positivity : 0 < 1/(n:ℝ)^2) he hf hp hp (by omega)
  rw [measure] at hu
  simp only [f,point,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,signal,
    Decay.hot_value] at hu
  have ha : mass (Decay.hot q s) ≤ value q s := by
    rw [squares hq hr hsp.le]
    exact value_mono hq hr hsp.le (by linarith)
  have hl : n ≤ q.L := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hw
  have hm := hc.bound hq hh hr hs hw hn
    (convolve_smooth _ (populated hp _) (diffuse hl) (point_smooth 0))
  have hi := (combine ha hu).trans (add_le_add_left hm _)
  unfold n at hi
  push_cast at hi
  exact hi.trans_eq (by ring)

theorem Cost.power (hc : Cost q D C) (hq : PureField q) (hh : q.h ≤ 1) (hr : Zone t K)
    (hs : 1 ≤ (2:ℝ)^N*q.h) (hw : 2^N ≤ q.L)
    (ht : (2:ℝ)^(4*r) ≤ s) : value q s ≤ (24*C+D)/(2:ℝ)^r := by
  by_cases hn : r ≤ N
  · exact hc.box_time hq hh hr hs hw hn ht
  have hp : 0 < s := lt_of_lt_of_le (by positivity) ht
  have hv := (value_bounds hq hr hp.le).1
  have he : (2:ℝ)^r ≤ q.h*s :=
    calc
      _ ≤ 2^N*q.h*2^r := le_mul_of_one_le_left (by positivity) hs
      _ = q.h*2^(N+r) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : N+r ≤ 4*r)).trans ht)
        q.field.le
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left he hv).trans
  rw [← mul_assoc,mul_comm (value q s)]
  exact ((le_div_iff₀ hp).mp (heat_tail hq hr hp)).trans (by linarith [hc.one,hc.cost])

theorem heat (D C : ℝ) (hd : 1 ≤ D) (hc : 0 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {t K μ N} {q : Box t K μ}, Cost q D C →
      PureField q → q.h ≤ 1 → Zone t K → 1 ≤ (2:ℝ)^N*q.h → 2^N ≤ q.L → Heat A q := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((Tile.absorb (8^8) 8).and (eventually_gt_atTop 0))
  let A := max (24*C+D) ((4*(m+1:ℝ))^8)
  refine ⟨A,le_trans (by linarith) (le_max_left ..),?_⟩
  intro t K μ N q h hq hh hr hs hw j hj
  let r := j/4
  by_cases hn : r < m
  · apply (value_bounds hq hr (by positivity : (0:ℝ) ≤ 2^j)).2.trans
    rw [le_div_iff₀ (by positivity),one_mul]
    have hv : (j:ℝ) ≤ 4*(m+1:ℝ) := by exact_mod_cast (show j ≤ 4*(m+1) by unfold r at hn; omega)
    exact (pow_le_pow_left₀ (by positivity) hv _).trans (le_max_right ..)
  obtain ⟨he,hp⟩ := hm r (not_lt.mp hn)
  have hjr : (j:ℝ) ≤ 8*r := by exact_mod_cast (show j ≤ 8*r by unfold r at *; omega)
  have hi := (pow_le_pow_left₀ (by positivity) hjr 8).trans ((le_of_eq (mul_pow ..)).trans he)
  apply (h.power hq hh hr hs hw (pow_le_pow_right₀
    (by norm_num : (1:ℝ)≤2) (by unfold r; omega : 4*r ≤ j))).trans
  exact div_le_div₀ (le_trans (by linarith) (le_max_left ..)) (le_max_left ..) (by positivity) hi

end XY.Square.Seed
