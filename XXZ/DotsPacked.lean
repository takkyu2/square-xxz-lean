module

public import XXZ.DotsAddress

/-!
# Decoding packed tiles and disjoint scalar products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def gather (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::u => Nat.add (slot p i) (Nat.mul 1024 (gather p u))

def collect (p : ℕ) : Pairs ℕ → ℕ
  | [] => 0
  | a::u => Nat.add (slot p a.1) (Nat.mul 1024
      (Nat.add (slot p a.2) (Nat.mul 1024 (collect p u))))

def tileKey (p : ℕ) (A : Label) : ℕ :=
  Nat.add A.1 (Nat.mul 8 (Nat.add A.2.length (Nat.mul 16 (gather p A.2))))

def matchKey (p : ℕ) (U : Pairs ℕ) : ℕ :=
  Nat.add U.length (Nat.mul 16 (collect p U))

def pixels : ℕ → ℕ → List Cell
  | 0, _ => []
  | n+1, q => pixel (q%1024)::pixels n (q/1024)

def endpoints : ℕ → ℕ → Match
  | 0, _ => []
  | n+1, q => (pixel (q%1024),pixel (q/1024%1024))::endpoints n (q/1024/1024)

def tile (q : ℕ) : Tile := (q%8,pixels (q/8%16) (q/8/16))
def unpack (q : ℕ) := endpoints (q%16) (q/16)

def short (n : ℕ) (a : Label) : Bool :=
  Nat.ble a.1 7 && Nat.ble a.2.length 15 && a.2.all (fun i => decide (i < n))

def small (n : ℕ) (u : Pairs ℕ) : Bool :=
  Nat.ble u.length 15 && (flat u).all (fun i => decide (i < n))

variable {p n : ℕ} {u : List ℕ} {a : Label} {U : Pairs ℕ}

theorem readSlot (p i q : ℕ) :
    (slot p i + 1024*q)%1024 = slot p i ∧ (slot p i + 1024*q)/1024 = q := by
  have := slot_bound p i
  omega

theorem pixels_eq (h : ∀ i ∈ u, i < n) :
    pixels u.length (gather p u) = u.map (picture p n) := by
  induction u with
  | nil => rfl
  | cons i l ih =>
    simp only [gather,Nat.add_eq,Nat.mul_eq,List.length_cons,pixels,(readSlot p i _).1,
      (readSlot p i _).2,ih (fun j hj => h j (List.mem_cons_of_mem i hj)),List.map_cons]
    simp only [picture,h i List.mem_cons_self,ite_true]

theorem tile_eq (p) (h : short n a) : tile (tileKey p a) = push (picture p n) a := by
  simp only [short,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,decide_eq_true_eq] at h
  let q := tileKey p a
  have he : q%8=a.1 ∧ q/8%16=a.2.length ∧ q/8/16=gather p a.2 := by
    simp only [q,tileKey,Nat.add_eq,Nat.mul_eq]
    omega
  change tile q = _
  rw [tile,he.1,he.2.1,he.2.2,pixels_eq h.2]; rfl

theorem endpoints_eq (h : ∀ i ∈ flat U, i < n) :
    endpoints U.length (collect p U) = carry (picture p n) U := by
  induction U with
  | nil => rfl
  | cons a l ih =>
    change ∀ i ∈ a.1::a.2::flat l, i < n at h
    simp only [List.forall_mem_cons] at h
    simp only [collect,Nat.add_eq,Nat.mul_eq,List.length_cons,endpoints,(readSlot p a.1 _).1,
      (readSlot p a.1 _).2,(readSlot p a.2 _).1,(readSlot p a.2 _).2,ih h.2.2]
    simp [carry,Prod.map,picture,h.1,h.2.1]

theorem match_eq (p) (h : small n U) : unpack (matchKey p U) = carry (picture p n) U := by
  simp only [small,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,decide_eq_true_eq] at h
  have he : matchKey p U % 16 = U.length ∧ matchKey p U / 16 = collect p U := by
    simp only [matchKey,Nat.add_eq,Nat.mul_eq]
    omega
  rw [unpack,he.1,he.2,endpoints_eq h.2]

end XY.Square.Dots
