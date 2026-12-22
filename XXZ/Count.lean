module

public import XXZ.Prices

/-!
# Integer tests on the clipped 6 × 5 window
-/

@[expose] public section
noncomputable section
namespace XY.Square.Price

def clear (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

def single (x y maskX maskY z : Nat) : Nat :=
  clear (Nat.lor (clear (Nat.land x maskX) y)
    (clear (Nat.land y maskY) x)) z

def west (x : Nat) := Nat.land (Nat.shiftLeft x 1) 486272924
def east (x : Nat) := Nat.land (Nat.shiftRight x 1) 243136462
def below (x : Nat) := Nat.land (Nat.shiftLeft x 6) 520091520
def above (x : Nat) := Nat.land (Nat.shiftRight x 6) 8126430

def inc (x : Nat) : Nat :=
  single (west x) (below x) 141813512 209314560 (Nat.lor (east x) (above x))

def dec (x : Nat) : Nat :=
  single (east x) (above x) 70906756 3270540 (Nat.lor (west x) (below x))

def tag (X Y : Nat) (g : Nat → Nat) (k : Nat) : Nat :=
  bif Nat.beq (Nat.land k (Nat.lor (Nat.land X (Nat.shiftRight k 1))
    (Nat.land Y (Nat.shiftRight k 6)))) 0 then 17592186044416 else g k

def tagH := tag 1634688 1106820 g1
def tagV := tag 1106820 51084 g6

def leftH (x : Nat) := Nat.land x 243136462
def rightH (x : Nat) := Nat.land (Nat.shiftRight x 1) 243136462
def leftV (x : Nat) := Nat.land x 8126430
def rightV (x : Nat) := Nat.land (Nat.shiftRight x 6) 8126430

def pos (x : Nat) : Nat :=
  Nat.add 800000000000 (Nat.add (tagH (leftH x)) (tagV (leftV x)))

def neg (x : Nat) : Nat :=
  Nat.add (tagH (rightH x)) (tagV (rightV x))

def diff (p n : Nat) := Nat.add (Nat.sub p n) (Nat.sub n p)
def pay (k : Nat) := Nat.add (move k) 1
def back (k : Nat) :=
  let d := diff (pos k) (neg k)
  Nat.div (Nat.add (Nat.mul d d) (move k)) (pay k)

def collect (f : Nat → Nat) (x : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, mask =>
    bif Nat.beq mask 0 then 0 else
      let r := Nat.land mask (Nat.sub mask 1)
      Nat.add (f (Nat.lor x (Nat.xor mask r))) (collect f x n r)

def total (x : Nat) :=
  Nat.add (collect pay x 30 (inc x)) (collect back x 30 (dec x))

def covered (x : Nat) : Nat :=
  Nat.add (box0 x) (Nat.add (box1 (Nat.shiftRight x 10)) (box2 (Nat.shiftRight x 20)))

def outflow (x : Nat) := Nat.add (f1 (leftH x)) (f6 (leftV x))
def inflow (x : Nat) := Nat.add (f1 (rightH x)) (f6 (rightV x))

def check (x : Nat) : Bool :=
  Nat.ble (Nat.mul 656 (Nat.add (total x) (inflow x)))
    (Nat.add (Nat.mul 113933264399505 (Nat.sub 41 (covered x))) (Nat.mul 656 (outflow x)))

def allowed (x n : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftLeft 1 n)
    (clear 520093662 (Nat.lor (east x) (above x)))) (Nat.shiftLeft 1 n)

def tree : Nat → Nat → Bool
  | 0, x => check x
  | n+1, x => tree n x && (bif allowed x n then tree n (Nat.add x (Nat.shiftLeft 1 n)) else true)


theorem joinBoth (n x : Nat) (ha : tree n x = true)
    (hb : tree n (Nat.add x (Nat.shiftLeft 1 n)) = true) : tree (n+1) x = true := by
  rw [tree,ha,hb]
  cases allowed x n <;> rfl

theorem joinOne (n x : Nat) (ha : tree n x = true)
    (hb : allowed x n = false) : tree (n+1) x = true := by
  rw [tree,ha,hb]
  rfl

end XY.Square.Price
