module

public import XXZ.PrismLocal

/-!
# Incident edge lists on a translated binary grid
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

abbrev Link := ℕ × Bool

def locate (p : Cell) := plus p ∘ pixel

theorem locate_inj (p : Cell) : Function.Injective (locate p) :=
  (show Function.Injective (plus p) from fun _ _ h => add_left_cancel h).comp pixel_inj

def tip (l : Link) := Nat.add l.1 (bif l.2 then 32 else 1)
def origin (l : Link) : Edge := (pixel l.1,l.2)
def legal (l : Link) :=
  Nat.blt (tip l) 1024 && (pixel (tip l) == pixel l.1 + step l.2)

theorem legal_edge {l : Link} (hl : legal l) (p : Cell) (x) :
    ∀ᶠ w in large, ∀ d,
      adOp (indexed w.L (aniso d) (sendEdge w (Spins.offset p (origin l))))
        (elem w (locate p) d x) =
      rowOp w (locate p) d (fire l.1 (tip l) x) := by
  simp only [legal,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at hl
  have hh : l.1 < tip l := Nat.lt_add_of_pos_right (by cases l.2 <;> decide)
  filter_upwards [bond_ad (locate_inj p) (hh.trans hl.1) hl.1 hh.ne x] with w hw d
  rw [← hw]
  simp only [indexed,sendEdge,Spins.offset,origin,locate,Function.comp_apply,plus,
    hl.2,point,project_add,add_assoc]

structure Plan where
  vertices : List ℕ
  links : List Link

def valid (s : Plan) :=
  s.links.all legal && decide (s.links.map origin).Nodup &&
    covers (s.vertices.map pixel) (s.links.map origin)

def dispatch (s : Plan) (x : ℕ) := s.links.flatMap fun l => fire l.1 (tip l) x

theorem gen_elem (w p d k) : gen w d (elem w p d k) =
    (d:ℂ)^degree k • gen w d (string w p (both k)) := by
  rw [gen,elem,ad_smul,smul_comm]; rfl

theorem total_smul {α : Type} (l : List α) (c : ℂ) (f : α → Op (Site L)) :
    c • total l f = total l fun a => c • f a := by
  induction l with
  | nil => simp
  | cons a l ih => rw [total_cons,smul_add,ih,total_cons]

theorem action {s : Plan} (hs : valid s) (hu : holds s.vertices (both x)) (p : Cell) :
    ∀ᶠ w in large, ∀ d,
      (2:ℂ) • gen w d (elem w (locate p) d x) =
      rowOp w (locate p) d (dispatch s x) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hs
  have hc : covers (s.vertices.map (locate p)) ((s.links.map origin).map (Spins.offset p)) := by
    rw [locate,← List.map_map]
    exact Spins.shift_cover p hs.2
  filter_upwards [support_gen hu (hs.1.2.map (Spins.offset_inj p)) hc,
    all_in (fun l hl => legal_edge (hs.1.1 l hl) p x)] with w hw he d
  rw [gen_elem,hw,total_map,total_map,total_smul,total_smul,rowOp,lin,dispatch,total_flat]
  apply total_eq
  intro l hl
  rw [← show adOp _ _ = total _ _ from he l hl d,partialOp,elem,ad_smul,
    smul_comm ((d:ℂ)^degree x),smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]

end XY.Square.Dots.Prism
