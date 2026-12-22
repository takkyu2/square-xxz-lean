module

public import XXZ.AimBoost

/-!
# Volume-first limits with a growing list of sites and a growing excess penalty
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def enumerate : ℕ → Cell := (exists_surjective_nat Cell).choose

theorem covers : Function.Surjective enumerate := (exists_surjective_nat Cell).choose_spec

def pins (i j : Cell) (L n : ℕ) : Marks (Site L) :=
  ⟨project L i,project L j,fun k => project L (enumerate k),n⟩

def funval (i j : Cell) (q : Parameters) (L n : ℕ) :=
  (pins i j L n).value q n

def bill (i j : Cell) (q : Parameters) (L n : ℕ) (x : ℝ) :=
  funval i j q L n x - funval i j q L n 0

theorem bill_mem (hq : Zone q.1 q.2.1) (i j : Cell) (L n : ℕ) (t : ℝ) :
    bill i j q L n t ∈ Set.Icc 0 (4+2*|t|) := by
  unfold bill funval
  exact ⟨sub_nonneg.mpr (value_min hq (Nat.cast_nonneg n) _ _),
    (sub_le_self _ (value_nn hq (Nat.cast_nonneg n) _ _)).trans
      (value_bound hq (Nat.cast_nonneg n) _ _)⟩

theorem bill_lift (hq : Zone q.1 q.2.1) (i j : Cell) (L n : ℕ) :
    Ribbon.Lift Ribbon.band (bill i j q L n) :=
  (value_lift hq (Nat.cast_nonneg n) (pins i j L n)).shift _

theorem rounds_live [F.NeBot] : (rounds F).NeBot := by
  rw [neBot_iff]
  intro h
  have hh : ∀ᶠ _i in rounds F, False := by rw [h]; simp
  exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec

theorem support (l : Road F p) [F.NeBot] (i j : Cell) :
    ∃ (U : Ultrafilter (ℕ × ι)) (g : ℝ → ℝ),
      (U : Filter (ℕ × ι)) ≤ rounds F ∧ Ribbon.Lift Ribbon.band g ∧
      ∀ t, Tendsto (fun a : ℕ × ι => bill i j (l.z a.2) (l.L a.2) a.1 t) U (𝓝 (g t)) := by
  have := rounds_live (F:=F)
  obtain ⟨U,hle⟩ := Ultrafilter.exists_le (rounds F)
  let A (a : ℕ × ι) := bill i j (l.z a.2) (l.L a.2) a.1
  have hz := ((first F).eventually l.zone).filter_mono hle
  have he (t) : ∃ x, Tendsto (fun a => A a t) U (𝓝 x) := by
    have hh : ∀ᶠ a in (U : Filter (ℕ × ι)), A a t ∈ Set.Icc 0 (4+2*|t|) :=
      hz.mono fun _ ha => bill_mem ha i j _ _ _
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun a => A a t)) hh
    exact ⟨x,hx⟩
  choose g hg using he
  refine ⟨U,g,hle,?_,hg⟩
  exact lift_closed (A:=A) band_open (hz.mono fun _ ha => bill_lift ha i j _ _)
    (B:=fun t => 4+2*|t|) (by fun_prop) (hz.mono fun _ ha t => (bill_mem ha i j _ _ t).2) hg

end XY.Square.Aim
