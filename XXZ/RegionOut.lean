module

public import XXZ.RegionEnlarge

/-!
# A valid recolored film with a flat exterior
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {G : p.Blocks → Component u} {A : Finset p.Blocks} {f : Component u → Bool}

theorem Prescribed.constant (h : Prescribed p A u G f v) : UniformOut p (pad p A) v := by
  intro i x y ha he
  rw [h i x (out_pad ha).1,h i y (by rw [← he]; exact (out_pad ha).1),he]

theorem Prescribed.static (h : Prescribed p A u G f v) (hp : Consensus p A u G) :
    StillOut p (pad p A) v := by
  intro i x ha
  obtain ⟨hx,hy⟩ := out_pad ha
  have hh := zone_time p i x
  have hm : zone p (i+1) x ∉ A := hh.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
  rw [h i x hx,h (i+1) x hm]
  rcases hh with he|he
  · rw [he]
  rw [he,hp.agree _ _ hx (close_next _ _)]

theorem reassign (ho : 2 ∣ L+3) (p : Layout L N) (u : Story L N)
    (G : p.Blocks → Component u) (hn : 4 ≤ p.t.count) (f : Component u → Bool) :
    ∃ v : Film L N, Crown.Valid (turns u) v ∧ UniformOut p (pad p (rawSet p u G)) v ∧
      StillOut p (pad p (rawSet p u G)) v ∧
      particle (dye ho (color u f 0)) = particle (dye ho (v 0)) := by
  have h : Consensus p (rawSet p u G) u G := raw_out
  obtain ⟨v,hv,hc,he⟩ := (h.coherent (ho:=ho) hn).apply f
  exact ⟨v,hv,hc.constant,hc.static h,he⟩

end XY.Square.Region
