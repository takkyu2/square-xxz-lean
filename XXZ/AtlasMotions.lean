module

public import XXZ.AtlasChannels

/-!
# Shared lattice motions and permutations of the spin pairings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}

def normPair (a : ℕ × ℕ) := if a.1 ≤ a.2 then a else a.swap

def ordered (f : ℕ → Cell) (a : ℕ × ℕ) := order (Prod.map f f a)

theorem order_swap (a : Cell × Cell) : order a.swap = order a := by
  rcases a with ⟨⟨x,y⟩,⟨z,t⟩⟩
  simp only [order,Prod.swap]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem reordering (f : ℕ → Cell) (p : Pairs ℕ) :
    (carry f p).map order = (p.map normPair).map (ordered f) := by
  simp only [carry,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,normPair,ordered]
  split
  · rfl
  exact (order_swap (Prod.map f f a)).symm

def pairs : ℕ → ℕ → Pairs ℕ
  | 0, _ => []
  | i+1, z => (Nat.land z 15,Nat.land (Nat.shiftRight z 4) 15)::pairs i (Nat.shiftRight z 8)

def arity (e : ℕ) := Nat.land e 15
def start (e : ℕ) := pairs (arity e) (Nat.shiftRight e 4)
def finishPairs (e : ℕ) := pairs (arity e) (Nat.shiftRight e 44)

def transfer (e : ℕ) :=
  let a := start e
  let b := finishPairs e
  let n := Nat.mul 2 (arity e)
  small n a && small n b && decide (flat a).Nodup && (a.map normPair).isPerm (b.map normPair)

def lo (x : ℕ) := Nat.shiftRight x 17
def hi (x : ℕ) := Nat.shiftRight x 117
def turns (x : ℕ) := action (Nat.shiftRight x 4)

def motion (x : ℕ) :=
  imageOk (hi x) (arity x) 0 &&
    scan (fun i => pixel (slot (hi x) i) == turns x (pixel (slot (lo x) i))) 0 (arity x)

def pairTest (x e : ℕ) := Nat.beq (arity x) (Nat.mul 2 (arity e))

def lhs (x e : ℕ) := matchKey (hi x) (start e)
def rhs (x e : ℕ) := matchKey (lo x) (finishPairs e)

theorem oriented {x e} (hx : motion x) (he : transfer e) (hs : pairTest x e) :
    ∀ᶠ w in large, moment w (unpack (lhs x e)) = moment w (unpack (rhs x e)) := by
  have hh := Bool.and_eq_true_iff.mp hx
  have hd := scanned hh.2
  simp only [transfer,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at he
  simp only [pairTest,Nat.beq_eq] at hs
  rw [← hs] at he
  let a := picture (hi x) (arity x)
  let b := picture (lo x) (arity x)
  have hp : ((carry a (start e)).map order).Perm ((carry a (finishPairs e)).map order) := by
    rw [reordering,reordering]
    exact he.2.map _
  have hn : (flat (carry a (start e))).Nodup := by
    rw [flat_map]
    exact he.1.2.map (picture_inj hh.1)
  have ha : carry a (finishPairs e) = carry (turns x) (carry b (finishPairs e)) := by
    have hm := (Bool.and_eq_true_iff.mp he.1.1.2).2
    have hu (i) (hi' : i ∈ flat (finishPairs e)) : a i = turns x (b i) := by
      have ht := of_decide_eq_true (List.all_eq_true.mp hm i hi')
      simpa [a,b,picture,ht] using eq_of_beq (hd i (Nat.zero_le _) (by omega))
    simp only [carry,List.map_map]
    apply List.map_congr_left
    rintro ⟨i,j⟩ h
    have hi' : i ∈ flat (finishPairs e) := List.mem_flatMap.mpr ⟨(i,j),h,by simp⟩
    have hj' : j ∈ flat (finishPairs e) := List.mem_flatMap.mpr ⟨(i,j),h,by simp⟩
    simp [Prod.map,hu _ hi',hu _ hj']
  filter_upwards [perm_moment hp hn] with w hw
  rw [ha] at hw
  rw [lhs,rhs,match_eq _ he.1.1.1,match_eq _ he.1.1.2]
  exact hw.trans ((moved w _).carry_ev _)

structure Checked (f : ℕ → Bool) where
  data : Index
  size : ℕ
  ok : Verified (f ∘ data) 0 size

theorem Checked.get {f : ℕ → Bool} (V : Checked f) {i} (h : i < V.size) :
    f (V.data i) = true := V.ok i (Nat.zero_le _) (by omega)

def Checked.join {f : ℕ → Bool} (p q : Checked f) : Checked f where
  data i := bif Nat.ble (Nat.succ i) p.size then p.data i else q.data (Nat.sub i p.size)
  size := Nat.add p.size q.size
  ok := by
    intro j _ hj
    simp only [Function.comp_apply,cond_eq_ite,Nat.ble_eq,Nat.sub_eq]
    split
    · exact p.get (by omega)
    · exact q.get (by simp only [Nat.add_eq] at hj; omega)

end XY.Square.Dots.Atlas
