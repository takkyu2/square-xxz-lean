module

public import XXZ.SparVacant

/-!
# Recovering the time block in a given shifted window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spar

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Tide Sail Keel Walls Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {H : ℕ} {M : Board L N} {d : Fin 4}

def times (p : Layout L N) (H : ℕ) (d : Fin 4) (j : p.Blocks) :=
  univ.image (window p H d j)

theorem window_shift (hp : p.t.width=2*H) (j : p.Blocks) (a : Fin H) (d : Fin 4) :
    Tide.slide (window p H d j a) (-offset H d) =
      slot p.t.size (j.1,⟨a,by omega⟩) := by
  rw [window,slide_add,show offset H d+a.val + -offset H d = a.val by omega]
  exact slide_slot p.t j.1 ⟨a,by omega⟩

theorem times_card (hp : p.t.width=2*H) (d : Fin 4) (j : p.Blocks) :
    (times p H d j).card = H := by
  have hi : Function.Injective (window p H d j) := by
    intro a b he
    have hv := congrArg (fun x => Tide.slide x (-offset H d)) he
    rw [window_shift hp,window_shift hp] at hv
    exact Fin.ext (congrArg (@Fin.val p.t.width) (Prod.mk.inj ((slot p.t.size).injective hv)).2)
  rw [times,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem times_eq (hp : p.t.width=2*H) {j k : p.Blocks}
    (h : i ∈ times p H d j) (g : i ∈ times p H d k) : j.1=k.1 := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,he⟩ := mem_image.mp g
  have hv := congrArg (fun x => Tide.slide x (-offset H d)) he.symm
  rw [window_shift hp,window_shift hp] at hv
  exact (Prod.mk.inj ((slot p.t.size).injective hv)).1

end XY.Square.Spar
