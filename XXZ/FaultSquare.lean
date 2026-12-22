module

public import XXZ.FaultMap
public import XXZ.GaugeEnergy

/-!
# The opposite side of a plaquette excludes a spurious creation at a matched bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {F G : Index (Edge L)} {e f : Edge L}

def Agrees (e : Edge L) (F : Index (Edge L)) := Disjoint (loss F) (reach boundary e)

theorem Agrees.mem (hf : Agrees e F) (h : f ∈ reach boundary e) :
    f ∈ F ↔ f ∈ walls (best F) := by
  have he : f ∉ loss F := fun hx => disjoint_left.mp hf hx h
  simp only [loss,mem_symmDiff] at he
  tauto

theorem Agrees.center (hf : Agrees e F) : e ∈ F ↔ e ∈ walls (best F) :=
  hf.mem (mem_insert_self ..)

theorem Agrees.side (hf : Agrees e F) (h : f ∈ boundary e) :
    f ∈ F ↔ f ∈ walls (best F) := hf.mem (mem_insert_of_mem h)

theorem plaquette (e : Edge L) :
    ∃ a ∈ boundary e, ∃ b ∈ boundary e, ∃ c : Edge L,
      a.1 = e.1 ∧ b.1 = tip e ∧ c.1 = tip a ∧ tip c = tip b := by
  let a : Edge L := (e.1,!e.2)
  let b : Edge L := (tip e,!e.2)
  have ha : ¬incident e (tip a) := by
    rintro (h|h)
    · exact neighbor_ne L e.1 (!e.2) h.symm
    · have he := congrArg Prod.snd (edge_unique (i := a) (j := e) rfl h)
      change (!e.2) = e.2 at he
      cases e.2 <;> simp_all
  have hb : ¬incident e (tip b) := by
    rintro (h|h)
    · exact edge_reverse (i := b) (j := e) rfl h
    · exact neighbor_ne L (tip e) (!e.2) h.symm
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,fun h => ha (h.mp (Or.inl rfl))⟩,
    b,mem_filter.mpr ⟨mem_univ _,fun h => hb (h.mp (Or.inr rfl))⟩,(tip a,e.2),rfl,rfl,rfl,?_⟩
  simp only [a,b,tip]
  abel

theorem obstruct (h : Clean σ) (he : e ∈ walls σ) :
    ¬Disjoint (walls σ) (boundary e) := by
  obtain ⟨a,ha,b,hb,c,hx,hy,hu,hv⟩ := plaquette e
  intro hd
  have hn : a ∉ walls σ := fun hk => disjoint_left.mp hd hk ha
  have hm : b ∉ walls σ := fun hk => disjoint_left.mp hd hk hb
  have hz := h e
  rw [mem_walls] at he hn hm
  rw [hx] at hn
  rw [hy] at hm
  apply h c
  rw [hu,hv]
  revert hn hm he hz
  cases σ e.1 <;> cases σ (tip e) <;> cases σ (tip a) <;> cases σ (tip b) <;> simp

theorem Agrees.hop (hf : Agrees e F) (hh : base boundary e F G ≠ 0) :
    e ∉ F ∧ F ∆ boundary e = G ∧ base boundary e F G = 1 := by
  have hn : F ∈ near boundary e := by_contra fun h => hh (base_far h G)
  have hd : ¬Disjoint F (boundary e) := by
    intro h
    have he : e ∈ F := by
      by_contra hc
      apply (mem_filter.mp hn).2
      apply disjoint_left.mpr
      intro i hi hi'
      rcases mem_insert.mp hi' with rfl|ha
      · contradiction
      · exact disjoint_left.mp h hi ha
    apply obstruct (clean F) (hf.center.mp he)
    exact disjoint_left.mpr (fun _ hm ht => disjoint_left.mp h ((hf.side ht).mpr hm) ht)
  simp only [base,part_flip,Matrix.sub_apply] at hh ⊢
  simp only [flip,create,of_apply,hd,false_and,ite_false,sub_zero] at hh ⊢
  split at hh
  · rename_i h
    exact ⟨h.1,h.2,ite_eq_left h⟩
  · contradiction

end XY.Square.Walls
