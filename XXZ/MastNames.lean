module

public import XXZ.MastBill

/-!
# Listing possible images by local probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}
variable {T : Finset (Brook.Loop u)} {i : M.r.Blocks} {l : ℕ}

def label (M : Board L N) (i : M.r.Blocks) (v : Story L N) :=
  (Sun.probes M.r i (Region.turns v)).image (loopAt v)

def names (M : Board L N) (A : Finset M.r.Blocks) (v : Story L N) :=
  univ.biUnion fun b : Dawn.Box => univ.biUnion fun i : A =>
    label M (i.val + Dawn.delta M.r b) v

def options (M : Board L N) (A : Finset M.r.Blocks) (v : Story L N) :=
  (names M A v).powerset.filter fun T => T.card ≤ A.card

theorem list {T' : Finset (Brook.Loop v)}
    (h : Raid M A u T) (he : Possible M u T v T') :
    T' ∈ options M A v := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,he.1.trans h.size⟩
  intro l' hl'
  obtain ⟨l,hl,hlv⟩ := he.2 l' hl'
  obtain ⟨i,hi,z,hz,hu,_⟩ := h.source l hl
  obtain ⟨w,hw,hc⟩ := hlv.1 z hu
  have hh := M.a.close hc
  rw [M.a.at_mark,M.a.at_mark,hz] at hh
  obtain ⟨b,hb⟩ := Dawn.move_box hh
  refine mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,?_⟩⟩
  obtain ⟨x,hx,he'⟩ := Sun.reaches hb.symm (Region.turns v)
  exact mem_image.mpr ⟨x,hx,Eq.trans he' hw⟩

end XY.Square.Mast
