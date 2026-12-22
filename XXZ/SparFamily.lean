module

public import XXZ.SparTick

/-!
# Summing over the choice of a missing edge in each cell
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

def mark (p : Layout L N) (j : p.Blocks) (x : Gale.Plot p) : Record L :=
  ((Gale.land p j x,false),true)

theorem stamp (hp : p.t.width=2*H) {j k : p.Blocks} {x y : Gale.Plot p}
    (he : mark p j x = mark p k y) (hi : i ∈ times p H d j) (hk : i ∈ times p H d k) :
    j=k := by
  have ha : Gale.land p j x = Gale.land p k y := congrArg (fun a => a.1.1) he
  have hx := (Prod.mk.inj ((slot p.x.size).injective (congrArg Prod.fst ha))).1
  have hy := (Prod.mk.inj ((slot p.y.size).injective (congrArg Prod.snd ha))).1
  exact Prod.ext (times_eq hp hi hk) (Prod.ext hx hy)

def failure (p : Layout L N) (H : ℕ) (d : Fin 4) (j : p.Blocks) (u : Story L N) :=
  ∃ x : Gale.Plot p, Harbor.emptyAt (mark p j x) (times p H d j) u

theorem tested (ht : p.t.width=2*H) (d : Fin 4)
    (hf : Fine (1/2) (1+M.d) M.mesh L)
    (he : a + Real.log (Fintype.card (Gale.Plot p)) ≤ H*M.mesh/8) :
    Rare M.weight M.norm a (failure p H d) := by
  intro S
  let Q := fun (f : S → Gale.Plot p) =>
    avoid (fun i : S => mark p i (f i)) (fun i : S => times p H d i) univ
  have h (f) : event M.weight (Q f) ≤ M.norm * Real.exp (-((Fintype.card S:ℝ)*(H*M.mesh/8))) := by
    rw [← card_univ]
    exact combined hf _ (fun _ => times_card ht _ _) (fun _ => rfl)
      (fun _ _ h _ hx hy => Subtype.ext (stamp ht h hx hy))
  refine (Dawn.menu M.hw (F:=Q) ?_ h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) M.hz)
  · intro u hu
    choose f hh using (fun i : S => show ∃ x, Harbor.emptyAt (mark p i x) (times p H d i) u
      from hu _ i.property)
    exact ⟨f,fun i _ => hh i⟩
  rw [Fintype.card_coe]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) S.card)]

end XY.Square.Spar
