module

public import XXZ.GaleProgram

/-!
# The reserve applies only to distinct direct bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {z Q H : ℕ} {h : p.t.width=z*(Q*H)} {f : Scheme p Q} {j : p.Blocks}
  {d : Wish L N}

omit [NeZero N] in
theorem spaced_program (h : p.t.width=z*(Q*H)) (f : Scheme p Q) (j : p.Blocks) :
    spaced (program h f j) := by
  intro d hd e he hn
  obtain ⟨k,_,rfl⟩ := mem_image.mp hd
  obtain ⟨r,_,rfl⟩ := mem_image.mp he
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,_,hx⟩ := mem_image.mp hi
  obtain ⟨y,_,hy⟩ := mem_image.mp hj
  exact hn (congrArg (wish h f j) (slotOf_inj (hx.trans hy.symm)).1)

omit [NeZero N] in
theorem wish_info (hd : d ∈ program h f j) : d.2.2 = false ∧
    ∀ i ∈ d.1, zone p i d.2.1.1 = j := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hd
  exact ⟨rfl,fun i hi => zone_eq.mpr
    ⟨run_inside h j k.1 i (within h f j k hi),label_start ..⟩⟩

omit [NeZero N] in
theorem used_info {v : Atom L N} (hv : v ∈ used (program h f j)) :
    v.2.2 = false ∧ zone p v.1 v.2.1.1 = j := by
  obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hv
  obtain ⟨hi,hh⟩ := mem_product.mp hx
  rw [mem_singleton.mp hh]
  exact ⟨(wish_info hw).1,(wish_info hw).2 _ hi⟩

theorem program_fill [NeZero Q] [NeZero H] (hg : good (program h f j) u) : Filled h j u := by
  apply filled
  intro w a
  obtain ⟨i,hi,he⟩ := hg _ (mem_image.mpr ⟨(w,a),mem_univ _,rfl⟩)
  exact ⟨i,within h f j (w,a) hi,he⟩

end XY.Square.Gale
