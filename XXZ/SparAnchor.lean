module

public import XXZ.SparWindows

/-!
# An opportunity on every passage from a tested cell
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

variable {j k l : ℕ} {a b c w : Site L} {f : Edge L} {r : Fin N}

variable {H : ℕ}

theorem anchored (hr : Run n B ho u z l) (hw : Wide L N n B)
    (hp : Sleet.Fits p n B) (hn : 0 < n) (hb : 2 ≤ B) (ht : p.t.width = 2*H)
    (hf : found p H (loc p z) u) :
    ∃ j < l, place u (visit ho u z j) := by
  by_contra! hs
  have hs' : stuck ho u z l := hs
  have hh : p.t.width ≤ |drift ho u z l none| := by
    obtain ⟨d,hd⟩ := hr.flee
    cases d with
    | some b => exact (not_lt.mpr hd ((hs'.holds le_rfl).1.bound hr hw hb b)).elim
    | none => simpa [normBound,Tide.rate,hp.time] using hd
  obtain ⟨k,hk⟩ := (Gale.tick_iff (p:=p) (j:=loc p z) (i:=z.1)).mp rfl
  obtain ⟨d,hd⟩ := Spar.choose ht k _ hh
  obtain ⟨a,ha⟩ := hf d z.2 (Gale.loc_eq (p:=p) (z:=z) (j:=loc p z) |>.mp rfl).2
  have he : Tide.slide z.1 (offset H d + a.val - k.val) = window p H d (loc p z) a := by
    let i := (loc p z).1
    have hx : Tide.slide (slot p.t.size (i,0)) k.val = z.1 := (slide_slot ..).trans hk
    conv_lhs => arg 1; rw [← hx]
    rw [slide_add,show (k.val:ℤ)+(offset H d+a.val-k.val) = offset H d+a.val by omega]
    rfl
  rw [← he] at ha
  exact hs'.interval (by have := hw.1; have : 2 ≤ n*B := (by nlinarith);omega)
    (hd a) _ ha (.inl rfl)

end XY.Square.Spar
