module

public import XXZ.PrismOffset

/-!
# Packing finite lists of Pauli letters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

def code : Trace → Mask
  | [] => (0,0)
  | a::l => product (singleBit a.1 a.2) (code l)

def countY : Trace → ℕ
  | [] => 0
  | a::l => Nat.add (offset a.2) (countY l)

def clear : Trace → Bool
  | [] => true
  | a::l =>
    Nat.blt a.1 1024 && Nat.beq (Nat.land (singleBit a.1 a.2).2 (code l).1) 0 && clear l

theorem letters (hp : Function.Injective p) {l : Trace} (hl : clear l) :
    ∀ᶠ w in large, run w (place p l) =
      (Complex.I ^ countY l) • string w p (code l) := by
  induction l with
  | nil => simp [place,run,countY,code,empty]
  | cons a l ih =>
    simp only [clear,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hl
    filter_upwards [product_eq hp (singleBit a.1 a.2) (code l),ih hl.2] with w hw he
    change ink w (p a.1) a.2 * run w (place p l) =
      (Complex.I^(offset a.2+countY l)) • string w p _
    rw [single_bit _ _ _ hl.1.1,he,Matrix.smul_mul,Matrix.mul_smul,hw,
      tweak_zero _ _ hl.1.2,one_smul,smul_smul,← pow_add,code]

def shade (a : Dye) : Dye :=
  match a with
  | .x => .y
  | .y => .x
  | .z => .z

def swapXY (l : Trace) := l.map (Prod.map id shade)

theorem rot_letters (w p l) :
    ev w.ψ (run w (place p l)) =
      (-1:ℂ)^countY l * ev w.ψ (run w (place p (swapXY l))) := by
  obtain ⟨U,hu,hx,hy,hz⟩ := turnXY w.L
  have he : act U (run w (place p l)) =
      (-1:ℂ)^countY l • run w (place p (swapXY l)) := by
    induction l with
    | nil => simp [place,run,swapXY,countY,hu.1.one]
    | cons a l ih =>
      have hh : act U (ink w (p a.1) a.2) =
          (-1:ℂ)^offset a.2 • ink w (p a.1) (shade a.2) := by
        cases a.2 <;> simp [ink,hx,hy,hz,offset,shade]
      change act U (ink w (p a.1) a.2 * run w (place p l)) =
        (-1:ℂ)^(offset a.2+countY l) •
          (ink w (p a.1) (shade a.2) * run w (place p (swapXY l)))
      rw [hu.1.act_mul,hh,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_add]
  rw [← parallel_ev (w:=w) (U:=U) ⟨hu,hz⟩,he,ev_smul]

theorem spatial_letters (w p l) {f : Cell → Cell} (hf : Motion w f)
    (hc : charge (l.map Prod.snd) = false) :
    ev w.ψ (run w (place (f ∘ p) l)) = ev w.ψ (run w (place p l)) := by
  obtain ⟨e,g,he⟩ := hf.lift
  have h := (he.run_move (place p l)).expectation w.ψ
  have hh : (place p l).map Prod.snd = l.map Prod.snd := by
    simp [place,Function.comp_def]
  have hm : (place p l).map (Prod.map f id) = place (f ∘ p) l := by
    simp [place,Function.comp_def]
  rwa [he.fixed,hh,hc,hm,show factor g false = 1 from rfl,one_smul] at h

end XY.Square.Dots.Prism
