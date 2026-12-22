module

public import XXZ.BrookFaces

/-!
# Area bounds for every direction at the block scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (p : Layout L N) (f : p.Blocks → α)

theorem time_le : tv (f ∘ loc p) ≤ tally (jump p f none) * (p.x.width*p.y.width) := by
  rw [← layers]
  refine lift_card p fun i j h => ?_
  simp only [Function.comp_apply,locate] at h
  have he : loc p (time (p.pos i j)) =
      (Region.index p.t (slot p.t.size (i.1,j.1)+1),i.2.1,i.2.2) := by
    simp only [loc,time,zone,Layout.pos,index_eq]
  rw [he] at h
  rcases at_end p.t i.1 j.1 with ha|⟨ha,hb⟩
  · simp [ha] at h
  exact ⟨by rcases i with ⟨a,b,c⟩; simpa [jump,Ice.arrow,ha] using h,hb⟩

theorem x_le :
    sv (f ∘ loc p) false ≤ tally (jump p f (some false)) * (p.t.width*p.y.width) := by
  rw [← columns]
  refine lift_card p fun i j h => ?_
  simp only [Function.comp_apply,locate] at h
  have he : loc p (space false (p.pos i j)) =
      (i.1,Region.index p.x (slot p.x.size (i.2.1,j.2.1)+1),i.2.2) := by
    have ht (x : Site L) : tip (x,false) = (x.1+1,x.2) := by
      ext <;> simp [tip,XY.step,project]
    simp only [loc,space,zone,Layout.pos,ht,index_eq]
    rfl
  rw [he] at h
  rcases at_end p.x i.2.1 j.2.1 with ha|⟨ha,hb⟩
  · simp [ha] at h
  exact ⟨by rcases i with ⟨a,b,c⟩; simpa [jump,Ice.arrow,ha] using h,hb⟩

theorem y_le :
    sv (f ∘ loc p) true ≤ tally (jump p f (some true)) * (p.t.width*p.x.width) := by
  rw [← rows]
  refine lift_card p fun i j h => ?_
  simp only [Function.comp_apply,locate] at h
  have he : loc p (space true (p.pos i j)) =
      (i.1,i.2.1,Region.index p.y (slot p.y.size (i.2.2,j.2.2)+1)) := by
    have ht (x : Site L) : tip (x,true) = (x.1,x.2+1) := by
      ext <;> simp [tip,XY.step,project]
    simp only [loc,space,zone,Layout.pos,ht,index_eq]
    rfl
  rw [he] at h
  rcases at_end p.y i.2.2 j.2.2 with ha|⟨ha,hb⟩
  · simp [ha] at h
  exact ⟨by rcases i with ⟨a,b,c⟩; simpa [jump,Ice.arrow,ha] using h,hb⟩

end XY.Square.Brook
