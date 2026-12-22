module

public import XXZ.AtlasLookup

/-!
# Reading rectangular and lower triangular parts of the spatial form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}

variable {F : Family} {p q : Region}

def single (B : Book) (D : Index) (s : Script) (X Y i : ℕ) (c : ℤ) :=
  bif c == 0 then blank else mulR c (query B D s X Y i)

theorem single_ok (B D s X Y i c) :
    Comes D (single B D s X Y i c) (fun w => (c:ℝ)*full w (tile X) (tile Y)) := by
  simp only [single,cond_eq_ite,beq_iff_eq]
  split
  · subst c
    simp only [Int.cast_zero,zero_mul]
    exact Eventually.of_forall fun _ => means_blank
  exact (query_ok B D s X Y i).mul _

def entrySum (B : Book) (D : Index) (s : Script) (X : ℕ) :
    List ℕ → List ℤ → ℕ → Report
  | Y::l, c::u, i => sumR (single B D s X Y i c) (entrySum B D s X l u (Nat.succ i))
  | _, _, _ => blank

theorem entrySum_ok (B D s X l z i) :
    Comes D (entrySum B D s X l z i)
      (fun w => onImages (fun Y => full w (tile X) (tile Y)) l z) := by
  induction l generalizing z i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a l ih =>
    cases z with
    | nil => exact Eventually.of_forall fun _ => means_blank
    | cons c u => exact (single_ok B D s X a i c).add (ih _ (i+1))

def cell (B : Book) (D : Index) (s : Script) (F : Family) (a b : Node) (i : ℕ) :=
  entrySum B D s a.site b.images (coefficients a b F) i

theorem cell_ok (B D s a b i) (hb : ∀ c ∈ F, Valid c.mode (b.part c)) :
    Comes D (cell B D s F a b i) (fun w => bond F w a b) := by
  filter_upwards [entrySum_ok B D s a.site b.images (coefficients a b F) i] with w hw
  rw [← coefficients_ok a b hb]
  exact hw

def across (B : Book) (D : Index) (s : Script) (F : Family) (d : ℕ) (a : Node) :
    Region → ℕ → Report
  | [], _ => blank
  | b::l, i => sumR (cell B D s F a b i) (across B D s F d a l (Nat.add i d))

theorem across_ok (B D s d a i) (hq : Good F q) :
    Comes D (across B D s F d a q i) (fun w => total q fun b => bond F w a b) := by
  induction q generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons b l ih =>
    exact (cell_ok B D s a b i fun c hc => hq c hc _ List.mem_cons_self).add
      (ih (i+d) fun c hc z hz => hq c hc z (List.mem_cons_of_mem _ hz))

def panel (B : Book) (D : Index) (s : Script) (F : Family) (d : ℕ) (q : Region) :
    Region → ℕ → Report
  | [], _ => blank
  | a::p, i => sumR (across B D s F d a q i)
    (panel B D s F d q p (Nat.add i (Nat.mul d q.length)))

theorem panel_ok (B D s d p i) (hq : Good F q) :
    Comes D (panel B D s F d q p i) (fun w => blockForm F w p q) := by
  induction p generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a p ih => exact (across_ok B D s d a i hq).add (ih _)

def triangle (B : Book) (D : Index) (s : Script) (F : Family) (d : ℕ) :
    Region → ℕ → Report
  | [], _ => blank
  | a::p, i => sumR
      (sumR (cell B D s F a a i) (mulR 2 (across B D s F d a p (Nat.add i d))))
      (triangle B D s F d p (Nat.add i (Nat.mul d (Nat.succ p.length))))

theorem triangle_ok (B D s d i) (hf : Certified F) (hp : Good F p) :
    Comes D (triangle B D s F d p i) (fun w => blockForm F w p p) := by
  induction p generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a p ih =>
    have ht : Good F p := fun c hc z hz => hp c hc z (List.mem_cons_of_mem _ hz)
    have ha := cell_ok (F:=F) B D s a a i fun c hc => hp c hc _ List.mem_cons_self
    have hh := (ha.add ((across_ok B D s d a (i+d) ht).mul 2)).add
      (ih (i+d*(p.length+1)) ht)
    filter_upwards [hh] with w hw
    have he : blockForm F w (a::p) (a::p) =
        bond F w a a + ((2:ℤ):ℝ) * total p (bond F w a) + blockForm F w p p := by
      simp only [blockForm,total_cons,total_add]
      rw [show total p (fun b => bond F w b a) = total p (bond F w a) from
        total_eq fun b hb => bond_symm hf ht hp hb List.mem_cons_self w]
      push_cast
      ring
    rw [he]
    exact hw

end XY.Square.Dots.Atlas
