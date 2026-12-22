module

public import XXZ.CohortBundle

/-!
# Shared rectangular and triangular Gram reductions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

variable {F : Group} {p q : Region}

def across (n : ℕ) (B : Book) (D : Index) (s : Script) (F : Group) (d : ℕ) (a : Node) :
    Region → ℕ → Report
  | [], _ => blank
  | b::l, i => sumR (cell n B D s F a b i) (across n B D s F d a l (Nat.add i d))

theorem across_ok (B D s d a i) (hi : m < n) (hq : Atlas.Good (F m) q) :
    Carries n m D (across n B D s F d a q i) (fun w => total q fun b => Atlas.bond (F m) w a b) := by
  induction q generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons b l ih =>
    exact (cell_ok B D s a b i hi fun c hc => hq c hc _ List.mem_cons_self).add
      (ih (i+d) fun c hc z hz => hq c hc z (List.mem_cons_of_mem _ hz))

def panel (n : ℕ) (B : Book) (D : Index) (s : Script) (F : Group) (d : ℕ) (q : Region) :
    Region → ℕ → Report
  | [], _ => blank
  | a::p, i => sumR (across n B D s F d a q i)
    (panel n B D s F d q p (Nat.add i (Nat.mul d q.length)))

theorem panel_ok (B D s d p i) (hi : m < n) (hq : Atlas.Good (F m) q) :
    Carries n m D (panel n B D s F d q p i) (fun w => blockForm (F m) w p q) := by
  induction p generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a p ih => exact (across_ok B D s d a i hi hq).add (ih _)

def triangle (n : ℕ) (B : Book) (D : Index) (s : Script) (F : Group) (d : ℕ) :
    Region → ℕ → Report
  | [], _ => blank
  | a::p, i => sumR
      (sumR (cell n B D s F a a i) (mulR 2 (across n B D s F d a p (Nat.add i d))))
      (triangle n B D s F d p (Nat.add i (Nat.mul d (Nat.succ p.length))))

theorem triangle_ok (B D s d i) (hi : m < n) (hf : Certified (F m)) (hp : Atlas.Good (F m) p) :
    Carries n m D (triangle n B D s F d p i) (fun w => blockForm (F m) w p p) := by
  induction p generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a p ih =>
    have ht : Atlas.Good (F m) p := fun c hc z hz => hp c hc z (List.mem_cons_of_mem _ hz)
    have ha := cell_ok (F:=F) B D s a a i hi fun c hc => hp c hc _ List.mem_cons_self
    have hh := (ha.add ((across_ok B D s d a (i+d) hi ht).mul 2)).add
      (ih (i+d*(p.length+1)) ht)
    filter_upwards [hh] with w hw
    have he : blockForm (F m) w (a::p) (a::p) =
        Atlas.bond (F m) w a a + ((2:ℤ):ℝ) * total p (Atlas.bond (F m) w a) + blockForm (F m) w p p := by
      simp only [blockForm,total_cons,total_add]
      rw [show total p (fun b => Atlas.bond (F m) w b a) = total p (Atlas.bond (F m) w a) from
        total_eq fun b hb => Atlas.bond_symm hf ht hp hb List.mem_cons_self w]
      push_cast
      ring
    rw [he]
    exact hw

end XY.Square.Dots.Cohort
