module

public import XXZ.MeshRigidity

/-!
# Signs and coordinate reduction for arbitrary displacements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset Sources Network

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}
variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p : Parameters} {d : Sources.Regime U p} {J : Sources.Marks d κ} {V W : κ → ℝ}
variable {F G : Network.Point d → ℝ} {q : ι → ℕ}
variable {s a₀ : ι → ℕ} {A B D : ℕ}

theorem Local.vertical (hl : Local d s) (hd : Prepared d) (hm : 0 < magnetization p)
    (hs : Tendsto s U atTop)
    {y : ι → ℤ} (hy : ∀ᶠ i in (U : Filter ι), |y i| ≤ s i)
    (hf : Potential d F 2) (hc : 0 < c) (hc' : c ≤ 1) :
    F (location d 0 y) - F 0 < c/2 := by
  let e := fun i => if y i < 0 then Network.reflect (d.road.L i) else Equiv.refl _
  have he (i : ι) : Network.Sym (e i) := by
    unfold e
    split
    · exact reflect_sym _
    exact fun _ _ _ v => rfl
  let G := fun x : Network.Point d => F fun i => e i (x i)
  have hg : Potential d G 2 := moved hf hd hm e he
  let H := fun x : Network.Point d => G fun i => exchangeAxes _ (x i)
  have hh : Potential d H 2 := moved hg hd hm _ (fun _ => exchange_sym _)
  let a := fun i => (y i).natAbs
  have ha : ∀ᶠ i in (U : Filter ι), a i ≤ s i := by
    filter_upwards [hy] with i hi
    rw [abs_le] at hi
    unfold a
    omega
  have h₀ : H 0 = F 0 := by
    unfold H G
    congr 1
    funext i
    unfold e
    split
    · rw [reflect_point]
      change ((0:Coord (d.road.L i)),-(0:Coord (d.road.L i))) = (0,0)
      rw [neg_zero]
    rfl
  have h₁ : H (location d (fun i => a i) 0) = F (location d 0 y) := by
    unfold H G
    congr 1
    funext i
    have hs : (a i:ℤ) = |y i| := Int.natCast_natAbs _
    change e i (project _ (0,(a i:ℤ))) = project _ (0,y i)
    rw [hs]
    unfold e
    split
    · rename_i h
      simp [abs_of_neg h,reflect_point,project]
    · rename_i h
      simp [abs_of_nonneg (not_lt.mp h)]
  by_contra! hw
  rw [← h₀,← h₁] at hw
  exact hl.rigid hd hm hs ha hh hc hc' hw

theorem Local.signal (hl : Local d s) (hd : Prepared d) (hm : 0 < magnetization p)
    (hs : Tendsto s U atTop) {x y : ι → ℤ}
    (hx : ∀ᶠ i in (U : Filter ι), |x i| ≤ s i ∧ |y i| ≤ s i)
    {t : ℝ} (ht : Network.Test p t c) :
    Network.signal d (Network.pair (location d x y) 0) t 1 < c*t^2 := by
  by_contra! he
  obtain ⟨F,hf,hg⟩ := ht.witness hd hm he
  have hc : 0 < c/2 := half_pos ht.gap
  have hc' : c/2 ≤ 1 := by linarith [ht.upper]
  let G := fun z : Network.Point d => F (location d x 0 + z)
  have hh : Potential d G 2 := moved hf hd hm _ (fun _ => shift_sym _)
  have h₁ := hl.vertical hd hm hs (hx.mono fun _ h => h.2) hh hc hc'
  let H := fun z : Network.Point d => F fun i => exchangeAxes _ (z i)
  have hu : Potential d H 2 := moved hf hd hm _ (fun _ => exchange_sym _)
  have h₂ := hl.vertical hd hm hs (hx.mono fun _ h => h.1) hu hc hc'
  have heq : location d x 0 + location d 0 y = location d x y := by
    funext i
    simp [location,← project_add]
  unfold G at h₁
  rw [heq,add_zero] at h₁
  change F (location d x 0) - F 0 < c/2/2 at h₂
  linarith only [hg,h₁,h₂]

end XY.Square.Mesh
