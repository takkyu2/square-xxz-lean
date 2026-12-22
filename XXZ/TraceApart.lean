module

public import XXZ.TraceBonds
public import XXZ.DotsImages

/-!
# Odd contractions vanish when the local spin supports are disjoint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {A B : Dots.Tile} {s r : ℕ} {k v : ℕ}

theorem separate_parts (h : ∀ x ∈ A.2, ∀ y ∈ B.2, x ≠ y) (c : Dye) :
    ∀ᶠ w in large, Commute (part w A c) (part w B c) := by
  have he : ∀ᶠ w in large, ∀ x ∈ A.2, ∀ y ∈ B.2, Dots.point w x ≠ Dots.point w y :=
    all_in fun x hx => all_in fun y hy => apart (h x hx y hy)
  filter_upwards [he] with w hw
  have hr (u : Stroke Cell) (hu : ∀ a ∈ u, a.1 ∈ A.2) :
      Commute (run w u) (part w B c) := by
    induction u with
    | nil => simp [run]
    | cons a u ih =>
      rw [run]
      exact (out_tint a.2 c (hw a.1 (hu a List.mem_cons_self))).mul_left
        (ih fun x hx => hu x (List.mem_cons_of_mem _ hx))
  unfold part art
  apply Commute.smul_left
  generalize Dots.row A.1 A.2.length c = l
  induction l with
  | nil => simp [draw]
  | cons a l ih =>
    rw [draw]
    exact ((hr _ (fun _ h' => (List.of_mem_zip h').1)).smul_left _).add_left ih

theorem vanish_gram (ha : Fit A) (hb : Fit B) (hp : Dots.odd A ≠ Dots.odd B)
    (h : ∀ x ∈ A.2, ∀ y ∈ B.2, x ≠ y) (c : Dye) :
    ∀ᶠ w in large, Dots.gram w A B c = 0 := by
  filter_upwards [separate_parts h c,part_adjoint ha c,part_adjoint hb c] with w h1 h2 h3
  apply skew_zero
  rw [conjTranspose_mul,conjTranspose_conjTranspose,h2,h3]
  cases hx : Dots.odd A <;> cases hy : Dots.odd B <;>
    simp [hx,hy,neg_mul,h1.eq] at hp ⊢

def mask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => Nat.lor (Nat.shiftLeft 1 (a%1024)) (mask n (a/1024))

def bits (k : ℕ) := mask (k/8%16) (k/128)

theorem bit_of_pixel {x : Cell} (hx : x ∈ pixels n v) :
    ∃ i, x = pixel i ∧ (mask n v).testBit i := by
  induction n generalizing v with
  | zero => simp [pixels] at hx
  | succ n ih =>
    simp only [pixels,List.mem_cons] at hx
    change ∃ i, x = pixel i ∧ ((1 <<< (v%1024)) ||| mask n (v/1024)).testBit i
    rcases hx with rfl|h
    · exact ⟨_,rfl,by simp [Nat.testBit_or,Nat.testBit_shiftLeft]⟩
    obtain ⟨i,hi,hj⟩ := ih h
    exact ⟨i,hi,by simp [Nat.testBit_or,hj]⟩

theorem no_intersection (h : Nat.land (bits k) (bits v) = 0) :
    ∀ x ∈ (tile k).2, ∀ y ∈ (tile v).2, x ≠ y := by
  rintro x hx _ hy rfl
  obtain ⟨i,hi,hx⟩ := bit_of_pixel hx
  obtain ⟨j,hj,hy⟩ := bit_of_pixel hy
  obtain rfl := pixel_inj (hi.symm.trans hj)
  have he := congrArg (fun a => Nat.testBit a i) h
  change ((bits k &&& bits v).testBit i) = _ at he
  simp only [bits,Nat.testBit_and,Nat.div_div_eq_div_mul,show 8*16=128 by decide] at he hx hy
  simp [hx,hy] at he

end XY.Square.Bands.Spins
