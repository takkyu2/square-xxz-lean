module

public import XXZ.FilmReadCap
public import XXZ.FilmReady
public import XXZ.Sheet.Strip.TestSound
public import XXZ.Sheet.Strip.RealPass

/-!
# Certificate coordinates from the far end toward the central spin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


def front (n : ℕ) : Row (n+1) ≃ Row n × Bool :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).symm.trans (Equiv.prodComm _ _)

def rear (n : ℕ) : Row (n+1) ≃ Row n × Bool :=
  (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm.trans (Equiv.prodComm _ _)

def bits (r : Bool) : (n : ℕ) → Row n ≃ Fin (2^n)
  | 0 => Equiv.ofUnique _ (Fin 1)
  | n+1 => (if r then rear n else front n).trans
      (((bits r n).prodCongr finTwoEquiv.symm).trans
        (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)))

def columnCode (w : ℕ) : Col w ≃ Fin (2^w*4) :=
  ((bits false w).prodCongr
    ((finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans finProdFinEquiv

def boundaryCode (r : ℕ) : Row (r+1+r) ≃ Fin (2^(r+1)*2^r) :=
  (Fin.appendEquiv (r+1) r).symm.trans
    (((bits false (r+1)).prodCongr (bits true r)).trans finProdFinEquiv)

def centerBit (r : ℕ) : Fin (r+1+r) := Fin.castAdd r (Fin.last r)

def tensor (w d : ℕ) (xs : Strip.Lanes.Slices) (c : Col w) :=
  Strip.column d 52 (2^w*4) (↑(2^50:ℕ)) xs (columnCode w c)

omit [DecidableEq X] [DecidableEq Y] in
theorem check_relabel {d : Type} [Fintype d] [DecidableEq d]
    (e : X ≃ Y) {t : Y → Mat d} {ρ : Mat d} {p r : d → ℝ} {ε δ s : ℝ}
    (h : Strip.Check t ρ p r ε δ s) :
    Strip.Check (t ∘ e) ρ p r ε δ s := by
  have hg : Strip.gram (t ∘ e) = Strip.gram t :=
    e.sum_comp fun y => t y * (t y)ᴴ
  have hp : Strip.push (t ∘ e) ρ = Strip.push t ρ :=
    e.sum_comp fun y => (t y)ᴴ * ρ * t y
  exact ⟨h.input,h.unitIn,h.unitOut,h.root,h.enclosure,by rw [hg]; exact h.defect,
    by rw [hp]; exact h.drift,h.nonneg,h.scaleIn,h.scaleOut,h.small⟩

def Good {d : Type} [Fintype d] [DecidableEq d] {w : ℕ}
    (V : Bool → Col w → Mat d) (p : Bool → d → ℝ) : Prop :=
  ∀ b, ∃ r, Strip.Check (V b) (diagonal (p b)) (p (!b)) r (1/10^12) (1/10^10) amp

theorem Good.realize {d : Type} [Fintype d] [DecidableEq d] {w : ℕ}
    {V : Bool → Col w → Mat d} {p : Bool → d → ℝ} (h : Good V p) :
    ∃ T : Bool → Option (d × d) → Col w → Mat d,
      Ready T (fun b => diagonal (p b)) none V := by
  choose r hr using h
  choose T ht hm using fun b => (hr b).realize (fun _ => false,false,false)
  exact ⟨T,⟨⟨ht,fun b => (hr b).input,fun b => (hr b).unitIn⟩,hm⟩⟩

end SquareBand.Film
