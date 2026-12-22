module

public import XXZ.BuoyPaint

/-!
# Splitting all eligible locations among the classes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable [NeZero H] [NeZero z]

def rack (f : p.Blocks → Hue) (b : Hue) := univ.filter (fun i => f i=b)

def choices (h : p.t.width=z*H) (M : Board L N) (c : ℝ) (u : Story L N)
    (P : Mark L N → Prop) (S : Finset p.Blocks) (w : Fin z) :=
  S.filter (fun i => light M.mesh c u ∧ Nonempty (Job h M u i w P))

def allot (h : p.t.width=z*H) (M : Board L N) (c : ℝ) (u : Story L N)
    (P : Mark L N → Prop) (f : p.Blocks → Hue) (k : Hue × Fin z) :=
  choices h M c u P (rack f k.1) k.2

theorem separated {f : p.Blocks → Hue} (hf : proper p univ f) (b : Hue) :
    Dawn.free p (rack f b) := by
  intro i hi j hj hn hm
  exact hn (hf i (mem_univ _) j (mem_univ _) hm
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

set_option maxRecDepth 4096 in
theorem wide (f : p.Blocks → Hue) (ha : light M.mesh c u) :
    (seats h M u P).card ≤ ∑ k, (allot h M c u P f k).card := by
  have hh : seats h M u P ⊆ univ.biUnion (fun k =>
      (allot h M c u P f k).image (fun i => (i,k.2))) := by
    rintro ⟨i,w⟩ hi
    simp only [mem_biUnion, mem_univ, true_and,mem_image]
    refine ⟨(f i,w),i,?_,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i,rfl⟩,ha,(mem_filter.mp hi).2⟩
  exact (card_le_card hh).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

end XY.Square.Buoy
