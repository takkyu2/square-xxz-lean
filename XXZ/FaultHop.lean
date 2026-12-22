module

public import XXZ.FaultSquare

/-!
# Local agreement transports the canonical repair through a hop
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {F G : Index (Edge L)} {e f : Edge L}

theorem step_outside (e : Edge L) : e ∉ boundary e := by
  exact fun h => (mem_filter.mp h).2 ⟨fun _ => Or.inr rfl,fun _ => Or.inl rfl⟩

theorem toggled (hG : F ∆ boundary e = G) (h : f ∈ boundary e) :
    f ∈ G ↔ f ∉ F := by
  rw [← hG,mem_symmDiff]
  tauto

theorem unchanged (hG : F ∆ boundary e = G) (he : e ∉ F) : e ∉ G := by
  simp [← hG,mem_symmDiff,he,step_outside]

theorem here (h : incident e f.1 ∨ incident e (tip f)) : f ∈ reach boundary e := by
  apply mem_insert.mpr
  by_cases hn : f = e
  · exact Or.inl hn
  · right
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro h'
    have hx := h.elim id h'.mpr
    have hy := h'.mp hx
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact neighbor_ne L f.1 f.2 (hx.trans hy.symm)
    · exact ‹f ≠ e› (edge_unique hx hy)
    · exact edge_reverse hx hy
    · exact neighbor_ne L f.1 f.2 (hx.trans hy.symm)

theorem opposite (hf : Agrees e F) (hg : Agrees e G) (hG : F ∆ boundary e = G)
    (he : e ∉ F) {x : Site L} (hx : incident e x) :
    switch e (best F) x = best G x := by
  have hd : e ∉ walls (best F) := mt hf.center.mpr he
  have hk : e ∉ walls (best G) := mt hg.center.mpr (unchanged hG he)
  rw [switch_at hd,ite_eq_left hx]
  have hs (d : Edge L) (hd : d ∈ boundary e) (ht : best F d.1 = true)
      (hv : best G d.1 = true) : False := by
    have hn : d ∉ F := fun h => clean F d ⟨ht,((mem_walls d).mp ((hf.side hd).mp h)).symm.trans ht⟩
    have hm := (hg.side hd).mp ((toggled hG hd).mpr hn)
    exact clean G d ⟨hv,((mem_walls d).mp hm).symm.trans hv⟩
  obtain ⟨a,ha,b,hb,_,hx',hy',_⟩ := plaquette e
  have ha' := hs a ha
  have hb' := hs b hb
  rw [hx'] at ha'
  rw [hy'] at hb'
  rw [mem_walls] at hd hk
  rcases hx with rfl|rfl <;> revert hd hk ha' hb' <;>
    cases best F e.1 <;> cases best F (tip e) <;> cases best G e.1 <;>
      cases best G (tip e) <;> simp

theorem switch_clean (hf : Agrees e F) (hg : Agrees e G) (hG : F ∆ boundary e = G)
    (he : e ∉ F) : Clean (switch e (best F)) := by
  have hd : e ∉ walls (best F) := mt hf.center.mpr he
  rintro f ⟨hx,hy⟩
  by_cases h : incident e f.1 ∨ incident e (tip f)
  · have hf' : f ∈ walls (switch e (best F)) := (mem_walls f).mpr (hx.trans hy.symm)
    rw [wall_switch hd,mem_symmDiff,← hf.mem (here h)] at hf'
    have hz := (hg.mem (here h)).mp (hG ▸ mem_symmDiff.mpr hf')
    rw [mem_walls] at hz
    apply clean G f
    rcases h with h|h
    · rw [opposite hf hg hG he h] at hx
      exact ⟨hx,hz.symm.trans hx⟩
    · rw [opposite hf hg hG he h] at hy
      exact ⟨hz.trans hy,hy⟩
  rw [switch_at hd,ite_eq_right (mt Or.inl h)] at hx
  rw [switch_at hd,ite_eq_right (mt Or.inr h)] at hy
  exact clean F f ⟨hx,hy⟩

theorem walls_unique_at (hw : walls σ = walls τ) {x : Site L} (hx : σ x = τ x) : σ = τ := by
  by_cases h : σ 0 = τ 0
  · exact walls_unique hw h
  let φ : Config (Site L) := fun i => !(τ i)
  have hw' : walls σ = walls φ := by
    rw [hw]
    ext e
    simp [φ]
  have hh : σ 0 = φ 0 := by
    unfold φ
    revert h
    cases σ 0 <;> cases τ 0 <;> simp
  have ht := (congrFun (walls_unique hw' hh) x).symm.trans hx
  simp [φ] at ht

theorem loss_step (hG : F ∆ boundary e = G) (hd : e ∉ walls σ) :
    walls (switch e σ) ∆ G = walls σ ∆ F := by
  rw [wall_switch hd,← hG,← symmDiff_assoc,symmDiff_right_comm (walls σ) (boundary e),
    symmDiff_symmDiff_cancel_right]

theorem transport (hf : Agrees e F) (hg : Agrees e G) (hG : F ∆ boundary e = G)
    (he : e ∉ F) : loss G = loss F ∧ best G = switch e (best F) := by
  have hF : G ∆ boundary e = F := by rw [← hG,symmDiff_symmDiff_cancel_right]
  have hn := unchanged hG he
  have hd := mt hf.center.mpr he
  have h1 := optimal G (switch_clean hf hg hG he)
  have h2 := optimal F (switch_clean hg hf hF hn)
  rw [loss_step hG hd] at h1
  rw [loss_step hF (mt hg.center.mpr hn)] at h2
  have hl : loss G = loss F := rating_eq (le_antisymm h1 h2)
  refine ⟨hl,walls_unique_at ?_ (opposite hf hg hG he (Or.inl rfl)).symm⟩
  have hh : walls (best G) ∆ G = walls (switch e (best F)) ∆ G := by
    rw [loss_step hG hd]; exact hl
  simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ G) hh

end XY.Square.Walls
