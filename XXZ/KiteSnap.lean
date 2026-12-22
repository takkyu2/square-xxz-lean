module

public import XXZ.KiteSlice

/-!
# Reading a time slice as an instantaneous block magnetization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem sheet_view (hp : Sleet.Fits p n B) (v : Film L N) (j : p.Blocks)
    (k : Fin p.t.width) :
    magnet (p.view j v ∘ sheet p k) =
      instant p.parity B v (pin p j + k.val • tick L N) := by
  have he : magnet (p.view j v ∘ sheet p k) = uniform (fun z : Gale.Plot p =>
      Sleet.mark p.parity v (pin p j + k.val • tick L N + Sleet.offset L N 0 z.1.val z.2.val)) := by
    apply congrArg uniform
    funext z
    have hh := pin_add p j (k,z)
    simp only [Sleet.span,Sleet.offset] at hh
    simp only [Sleet.offset,zero_smul,zero_add]
    rw [add_assoc,← add_assoc (k.val • tick L N),hh]
    rfl
  rw [he]
  unfold Gale.Plot
  rw [hp.x,hp.y]; rfl

def reading (p : Layout L N) (v : Film L N) (j : p.Blocks) (k : Fin p.t.width) :=
  magnet (p.view j v ∘ sheet p k)

omit [NeZero N] in
theorem mean (p : Layout L N) (v : Film L N) (j : p.Blocks) :
    magnet (p.view j v) = uniform (reading p v j) := by
  rw [magnet,take_product]
  rfl

def arrival (p : Layout L N) (k : Fin p.t.width) (v : Film L N) (j : p.Blocks) :=
  reading p v j 0 - reading p v j k

theorem arrives (hp : Sleet.Fits p n B) (v : Film L N) (k : Fin p.t.width) :
    arrival p k v = shortChange p.parity B (pin p) 0 k v := by
  funext j
  simp only [arrival,reading,sheet_view hp,shortChange,Fin.val_zero,zero_smul,add_zero]

end XY.Square.Kite
