module

public import XXZ.ColorFold

/-!
# Lattice involutions and the neutral spin projection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

theorem shifted {f : Cell → Cell} (hf : Function.Involutive f) (hr : Rigid f)
    (hw : p.flavor = .mirror → Function.Commute wall f)
    (ht : p.flavor = .mirror → ∀ v : Cell, 0 ≤ v.1 → 0 ≤ (f v).1) :
    Symmetry p (Q p) (shift f) := by
  refine ⟨fun {_} _ => shift_twice hf _,?_,?_⟩
  · intro A ha
    refine ⟨?_,(show same p.charged A from ha.2.1).shifted f,?_,?_⟩
    · simpa [shift,Prod.map_def,Function.comp_def] using ha.1.map hf.injective
    · intro h t h'
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h'
      exact ht h _ (ha.2.2.1 h _ hy)
    · intro h
      rw [sign_shift,← shift_quarter f A,sign_shift]
      exact ha.2.2.2 h
  intro w A B ha hb
  have hu : same p.charged A := ha.2.1
  have hv : same p.charged B := hb.2.1
  rw [Q,Q]
  cases h : p.flavor
  · exact regular_shift hr w hu hv
  · exact gap_shift hr w hu hv
  change reflected w (shift f A) (shift f B) = reflected w A B
  have he : shift wall (shift f B) = shift f (shift wall B) := by
    rw [shift_shift,shift_shift,show wall ∘ f = f ∘ wall from funext (hw h)]
  rw [reflected,reflected,he,regular_shift hr w hu (hv.shifted wall)]
  simp only [convert,parity_shift]

theorem quarter_twice (h : signY x * signY (quarter x) = 1) : quarter (quarter x) = x := by
  have he : Prism.shade ∘ Prism.shade = id := by funext a; cases a <;> rfl
  have hs : Prod.map (@id Cell) Prism.shade ∘ Prod.map id Prism.shade = id := by
    funext ⟨t,c⟩
    exact Prod.ext rfl (congrFun he c)
  rw [quarter,quarter]
  change Atom.mk (x.sign * signY x * signY (quarter x)) _ = _
  rw [mul_assoc,h,mul_one,List.map_map,hs,List.map_id]

theorem quarter_charge (u : Stroke Cell) :
    Dots.charge ((u.map (Prod.map id Prism.shade)).map Prod.snd) =
      Dots.charge (u.map Prod.snd) := by
  induction u with
  | nil => rfl
  | cons x u ih => rcases x with ⟨t,c⟩; cases c <;> simp [Prism.shade,Dots.charge,ih,-List.map_map]

theorem turned (hp : p.charged = false) : Symmetry p (Q p) quarter := by
  refine ⟨fun {_} h => quarter_twice (h.2.2.2 hp),?_,fun _ {_ _} _ _ => q_quarter ..⟩
  intro A ha
  refine ⟨?_,(quarter_charge _).trans ha.2.1,?_,?_⟩
  · simpa [quarter,Function.comp_def,Prod.map_def] using ha.1
  · intro h t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    exact ha.2.2.1 h y hy
  intro h
  rw [quarter_twice (ha.2.2.2 h),mul_comm,ha.2.2.2 h]

end XY.Square.Dots.SpinForm
