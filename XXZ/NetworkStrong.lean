module

public import XXZ.NetworkWeak

/-!
# A large pair gain creates a uniformly bounded witness on every enlargement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

theorem response_bound (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (hc : Cone X Y) (i : κ) :
    |response d J hX Y i| ≤ 1 := by
  have hp : 0 ≤ X + Y := fun j => by
    change 0 ≤ X j + Y j
    linarith [(abs_le.mp (hc j)).1]
  have hq : 0 ≤ X - Y := fun j => sub_nonneg.mpr (abs_le.mp (hc j)).2
  have hl := linear_pos d J hm hX hp i (h.axis J hm hX i)
  have hu := linear_pos d J hm hX hq i (h.axis J hm hX i)
  rw [map_add,h.ward J hm] at hl
  rw [map_sub,h.ward J hm] at hu
  unfold response
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [Fintype κ] in
theorem push_abs (f : τ → κ) (B : τ → ℝ) (i : κ) :
    |push f B i| ≤ push f (fun j => |B j|) i := by
  unfold push
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun j _ => by split <;> simp

theorem push_abs_sum (f : τ → κ) (B : τ → ℝ) :
    ∑ i, |push f B i| ≤ ∑ j, |B j| := by
  apply le_trans _ (push_sum f (fun j => |B j|)).le
  exact sum_le_sum fun i _ => push_abs f B i

omit [Fintype κ] in
theorem push_cone (f : τ → κ) {A B : τ → ℝ} (hc : Cone A B) (ht : 0 < t) :
    Cone (pad (push f A) t) (push f B) := by
  intro i
  apply (push_abs f B i).trans
  apply le_add_of_le_of_nonneg _ ht.le
  exact sum_le_sum fun j _ => by split; exact hc j; exact le_rfl

theorem form_cap (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (hc : Cone X Y) : cost d J hX Y ≤ ∑ i, |Y i| := by
  apply (sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (hX i).le
    (sq_nonneg (response d J hX Y i)))).trans
  apply sum_le_sum
  intro i _
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (response_bound h hm J hX hc i))

theorem Test.strong (ht : Test p r c) (h : Prepared d) (hm : 0 < magnetization p)
    (J : Marks d κ) (f : Bool → κ)
    (hl : c*r^2 ≤ signal d (fun i => J i ∘ f) r 1) :
    ∃ V, Bounded d J V 2 ∧ (∀ i, |V i| ≤ 1) ∧ c/2 ≤ V (f true) - V (f false) := by
  obtain ⟨t,hp,hs⟩ : ∃ t : ℝ, 0 < t ∧ 2 * Fintype.card κ * t < c*r^2/4 := by
    have hh : Tendsto (fun t : ℝ => 2 * Fintype.card κ * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
        (a:=(0:ℝ)) (s:=Set.Ioi 0))).const_mul (2*(Fintype.card κ:ℝ))
    exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (hh.eventually (gt_mem_nhds (by have := ht.pos; have := ht.gap; positivity)))).exists
  let A := fun _ : Bool => (1:ℝ)
  let B := dip 1
  let X := pad (push f A) t
  let Y := push f B
  have hX : Interior X := push_pad f (uniform zero_lt_one) hp
  have hc : Cone X Y := push_cone f (dip_cone zero_lt_one) hp
  have hu : (∑ i, |Y i|) ≤ 2 := by
    apply (push_abs_sum f B).trans
    norm_num [B,dip,Fintype.sum_bool]
  refine ⟨response d J hX Y, (induced h hm _ _ _).weaken
    ((form_cap h hm J hX hc).trans hu),response_bound h hm J hX hc,?_⟩
  have ha := gain_upper h hm J hX hc ht.pos ht.small
  have hb := (pad_price d J hm (push f A) (r • Y) hp.le).1
  rw [show gain d J (push f A) (r • Y) = signal d (fun i => J i ∘ f) r 1 from
    push_gain d J f A B r] at hb
  have he : form d J hX Y = response d J hX Y (f true) - response d J hX Y (f false) := by
    rw [form,show (∑ i, Y i * linear d J hX i Y) = _ from push_mul f B (response d J hX Y),
      Fintype.sum_bool]
    simp [B,dip,sub_eq_add_neg]
  rw [← he]
  have hr := ht.pos
  have hx := mul_le_mul_of_nonneg_right hu (mul_nonneg (error_nonneg p) hr.le)
  have hh : (∑ i, |Y i|) * (error p*r) ≤ c/4 := by linarith only [hx,ht.remainder]
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  change _ ≤ gain d J X (r • Y) at hb
  linarith only [ha,hb,hl,hs,mul_le_mul_of_nonneg_left hh (sq_nonneg r)]

end XY.Square.Network
