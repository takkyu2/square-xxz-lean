module

public import XXZ.WickNew

/-!
# The full operation connects exactly the required strands
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Knot

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Batch
variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)}
  (pack : Batch B h M u A w (pool M u T I) F) (hf : Fill u (A.biUnion F) v)

include pack hf

theorem connection (hv : link v i e) (hu : ¬link u i e) :
    Cord.joins M I u (relation B h A w u v) T i e := by
  obtain ⟨j,hj,r,hr,rfl,ha⟩ := pack.latest hf hv hu
  obtain ⟨hx,hy,he⟩ := pack.joins_at hf hj hr ha
  let d := (pack.pass j hj).job
  refine ⟨⟨_,_,hx,he.left,?_⟩,⟨_,_,hy,he.right,_,d.wanted.2,?_⟩⟩
  · rw [pack.line hj (pack.targets hj).1,d.line]
    exact d.wanted.1
  rw [clock_zero]
  exact d.owner

theorem done (t : Tower n p M.p) (hz : z=B^16*B) : made M I u v T :=
  ⟨_,pack.trace hf t hz,fun _ _ hv hu => pack.connection hf hv hu⟩

end Batch

end XY.Square.Spool
