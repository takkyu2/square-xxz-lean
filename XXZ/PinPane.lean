module

public import XXZ.PinSumToll

/-!
# Embedding small periodic boxes and replacing their states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}

def windowMap (L n : ℕ) := project L ∘ (liftSite n)

theorem lift_window (hn : n ≤ L) (i : Site n) :
    liftSite L (windowMap L n i) = liftSite n i := by
  have h₁ := i.1.val_lt
  have h₂ := i.2.val_lt
  simp only [liftSite, Function.Embedding.coeFn_mk, windowMap, Function.comp_apply,project,
    Int.cast_natCast,ZMod.val_natCast_of_lt (n:=L+3) (a:=i.1.val) (by omega),
    ZMod.val_natCast_of_lt (n:=L+3) (a:=i.2.val) (by omega)]

def embed (hn : n ≤ L) : Site n ↪ Site L := ⟨windowMap L n, by
  intro i j h
  exact (liftSite n).injective ((lift_window hn i).symm.trans
    ((congrArg (liftSite L) h).trans (lift_window hn j)))⟩

theorem embedded (hn : n ≤ L) : Pane (embed hn) := by
  intro i d hd
  change project L (liftSite n _) = project L (liftSite n _) + _
  rw [off_seam i d hd,project_add]

theorem pull_inside (hn : n ≤ L) (ω : State) :
    pull (embed hn) (pull (liftSite L) ω) = pull (liftSite n) ω := by
  funext l
  have he : (liftSite L) ∘ (embed hn) = (liftSite n : Site n → Cell) :=
    funext (lift_window hn)
  simp only [pull,relabel_comp,he]

def surface (p : Parameters) := (8*|p.1| + 4*|p.2.1|) + 12*size p

theorem replace (p : Parameters) (hn : n ≤ L) (hω : TI ω) (hv : mass ψ = 1)
    {φ} (hg : Ground p.1 p.2.1 p.2.2 L φ) :
    total p.1 p.2.1 p.2.2 n (pull (embed hn) (pureMoments ψ)) ≤
      volume n * densityEnergy p.1 p.2.1 p.2.2 ω + surface p * (n+3:ℝ) +
        (energy p.1 p.2.1 p.2.2 L ψ - energy p.1 p.2.1 p.2.2 L φ) := by
  have hu := pure_valid hv
  have hw : Valid (pull (liftSite L) ω) := hω.1.valid.restrict _
  have he := splice_bound p hu hw (embedded hn)
  rw [pull_inside,total_pure] at he
  have hg' := hg.le_total (splice_mem (f:=embed hn) hu hw)
  have hs : total p.1 p.2.1 p.2.2 n (pull (liftSite n) ω) ≤ _ :=
    seam_total p.1 p.2.1 p.2.2 n hω
  unfold surface
  linarith only [he,hg',hs]

end XY.Square.Pin
