module

public import XXZ.RouteCost

/-!
# Removing an excursion to a distant edge
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Route

open Finset

variable {I : Type} [DecidableEq I] {d : I → I → ℝ} {x y z : I} {S T : Finset I} {r s : ℝ}

omit [DecidableEq I] in
theorem bypass (h : Travel d) {i j e : I} (hi : i ∈ S) (hj : j ∈ S) :
    d i j ≤ (∑ k ∈ S, 16 / d k e) * (d i e * d e j) := by
  have ht (a : I) (ha : a ∈ S) : 16 / d a e ≤ ∑ k ∈ S, 16 / d k e :=
    single_le_sum (f := fun k => 16 / d k e) (fun k _ => div_nonneg (by norm_num) (h.pos k e).le) ha
  refine (h.bridge i e j).trans ?_
  rcases le_total (d i e) (d e j) with he|he
  · rw [max_eq_right he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht i hi)
      (mul_nonneg (h.pos ..).le (h.pos ..).le))
    rw [← mul_assoc,div_mul_cancel₀ _ (h.pos ..).ne']
  rw [max_eq_left he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht j hj)
    (mul_nonneg (h.pos ..).le (h.pos ..).le))
  rw [h.reverse e j,mul_comm (d i e),← mul_assoc,div_mul_cancel₀ _ (h.pos ..).ne']

theorem cheaper (h : Travel d) (hs : S.Nonempty) {e : I} (w : Walk d x x T r)
    (ht : insert e S ⊆ T) : cost d S ≤ (∑ k ∈ S, 16 / d k e) * r := by
  obtain ⟨y,hy⟩ := hs
  have hw := w.root (ht (mem_insert_of_mem hy))
  obtain ⟨A,B,u,v,ha,hb,rfl,rfl⟩ := hw.cut (ht (mem_insert_self ..))
  obtain ⟨i,U,c,hi,hU,hs,hc⟩ := (ha.back h).trim h hy
  obtain ⟨j,V,z,hj,hV,hv,hz⟩ := hb.trim h hy
  have hw' := ((hU.back h).join (edge d i j)).join hV
  have hl : S ⊆ U ∪ {i,j} ∪ V := by
    intro k hk
    rcases mem_union.mp (ht (mem_insert_of_mem hk)) with hA|hB
    · exact mem_union_left _ (mem_union_left _ (hs (mem_inter.mpr ⟨hA,hk⟩)))
    · exact mem_union_right _ (hv (mem_inter.mpr ⟨hB,hk⟩))
  have h1 := zero_lt_one.trans_le (hU.low h)
  have h2 := zero_lt_one.trans_le (hV.low h)
  have h3 := zero_lt_one.trans_le (ha.low h)
  have h4 : 0 ≤ ∑ k ∈ S, 16 / d k e :=
    sum_nonneg fun _ _ => div_nonneg (by norm_num) (h.pos ..).le
  rw [h.reverse e i] at hc
  refine (walk_le h hw' hl).trans ?_
  calc
    _ ≤ c * ((∑ k ∈ S, 16 / d k e) * (d i e*d e j)) * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bypass h hi hj) h1.le) h2.le
    _ = (∑ k ∈ S, 16 / d k e) * (d i e*c * (d e j*z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hc hz (mul_pos (h.pos ..) h2).le h3.le) h4

theorem erase [Nonempty I] (h : Travel d) (hs : S.Nonempty) (e : I) :
    cost d S ≤ (∑ k ∈ S, 16 / d k e) * cost d (insert e S) := by
  have hp : 0 < ∑ k ∈ S, 16 / d k e := sum_pos (fun _ _ => div_pos (by norm_num) (h.pos ..)) hs
  rw [mul_comm,← div_le_iff₀ hp]
  refine le_csInf (available _ _) ?_
  rintro r ⟨x,T,w,ht⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact cheaper h hs w ht

end XY.Square.Walls.Route
