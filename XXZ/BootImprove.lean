module

public import XXZ.BootSingle

/-!
# A uniform gain of two logarithmic powers, with the source controlling very long times
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three
open scoped ComplexOrder

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ}

theorem Data.late {d : ℕ} (h : Data D δ N q) (hn : N ≤ n)
    (hu : (2:ℝ)^(64*n) ≤ u) (hj : (j:ℝ)^d ≤ 2^n) : value q u * (j:ℝ)^d ≤ 1 := by
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hv := (value_bounds h.pure h.pars.zone hp.le).1
  have hh := heat_tail h.pure h.pars.zone hp
  have he : (j:ℝ)^d ≤ q.h * u :=
    calc
      _ ≤ 2^n := hj
      _ ≤ (2^N * q.h) * 2^n := le_mul_of_one_le_left (by positivity) h.floor
      _ = q.h * 2^(N+n) := by rw [pow_add]; ring
      _ ≤ q.h * u := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : N+n ≤ 64*n)).trans hu)
        q.field.le
  exact (mul_le_mul_of_nonneg_left he hv).trans (by
    rw [← mul_assoc,mul_comm (value q u)]
    exact (le_div_iff₀ hp).mp hh)

theorem shape_improve {k : ℕ} (hle : 4 ≤ k) (ha : 0 ≤ A) (D : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {t K μ N} {q : Box t K μ}, Data D δ N q → Tile.Quiet q.v δ C (pad N) →
      Shape q.v A (k*2) (pad N) →
      ∀ j : ℕ, ∀ u : ℝ, 2^j ≤ u → value q u * (j:ℝ)^((k+1)*2) ≤ B := by
  have hc' : 0 ≤ C := by linarith
  let B := max 1 √((2+16*(A+1)^3)/(8*δ))
  have hb : 1 ≤ B := le_max_left ..
  have hB : 2+16*(A+1)^3 ≤ 8*δ*B^2 := by
    rw [← div_le_iff₀' (by positivity)]
    exact (Real.sqrt_le_iff.mp (show √((2+16*(A+1)^3)/(8*δ)) ≤ B from le_max_right ..)).2
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((good_scales hle A hd hd' hc' D).and (Tile.absorb (128^((k+1)*2)) ((k+1)*2)))
  let F := (δ+B^2)/(4*δ^2)
  let W := max 1 (max ((64*(m+1:ℝ))^((k+1)*2)) (F*128^((k+1)*2)))
  refine ⟨W,le_max_left ..,?_⟩
  intro t K μ N q h hA hS j v hv
  have hp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hh := value_bounds h.pure h.pars.zone hp.le
  let n := j/64
  by_cases hn : n < m
  · have he : (j:ℝ) ≤ 64*(m+1:ℝ) := by
      exact_mod_cast (show j ≤ 64*(m+1) by unfold n at hn; omega)
    exact ((mul_le_mul_of_nonneg_right hh.2 (by positivity : (0:ℝ) ≤ (j:ℝ)^((k+1)*2))).trans
      (by rw [one_mul]; exact pow_le_pow_left₀ (by positivity) he _)).trans
      ((le_max_left ..).trans (le_max_right ..))
  have hn' := le_of_not_gt hn
  have hpos : 0 < n := by have := (hm n hn').1.large; omega
  have hj : (j:ℝ) ≤ 128*n := by
    exact_mod_cast (show j ≤ 128*n by unfold n at *; omega)
  have hk : (j:ℝ)^((k+1)*2) ≤ 128^((k+1)*2)*(n:ℝ)^((k+1)*2) :=
    (pow_le_pow_left₀ (by positivity) hj ((k+1)*2)).trans_eq (mul_pow ..)
  have he : (2:ℝ)^(64*n) ≤ v :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by unfold n; omega : 64*n ≤ j)).trans hv
  by_cases hlate : N ≤ n
  · exact (h.late hlate he (hk.trans (hm _ hn').2)).trans (le_max_left ..)
  have ht := h.single hA hS hle ha hd hb hB
    (by omega : n+1 ≤ N) (fun k hl => (hm k (by omega)).1) he
  have hs : value q v * (n:ℝ)^((k+1)*2) ≤ F := invert_single hd hpos hh.1 ht
  apply (mul_le_mul_of_nonneg_left hk hh.1).trans
  rw [mul_comm (128^((k+1)*2):ℝ),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 128^((k+1)*2))).trans
    ((le_max_right ..).trans (le_max_right ..))

theorem quiet_improve (D : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {t K μ N} {q : Box t K μ}, Data D δ N q → Tile.Quiet q.v δ C (pad N) →
      ∀ j : ℕ, ∀ u : ℝ, 2^j ≤ u → value q u * (j:ℝ)^10 ≤ B := by
  obtain ⟨B,hb,hh⟩ := shape_improve (k:=4) (by decide) (A:=C) (by linarith) D hd hd' hc
  exact ⟨B,hb,fun h hq => hh h hq hq.spatial⟩

theorem improve (hD : 1 ≤ D) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {t K μ N} {q : Box t K μ}, Data D δ N q → Heat A q →
      ∀ j : ℕ, ∀ u : ℝ, 2^j ≤ u → value q u * (j:ℝ)^10 ≤ B := by
  obtain ⟨C,hc,hu⟩ := bridge_scale D A hD ha
  obtain ⟨B,hb,hf⟩ := quiet_improve D hd hd' hc
  exact ⟨B,hb,fun h hA => hf h (hu h.pars h.pure h.bound hA h.mag h.space)⟩

end XY.Square.Bootstrap
