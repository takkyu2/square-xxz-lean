module

public import XXZ.Sheet.Strip.Station

/-! Gram matrix of a group of rows. -/
@[expose] public section

namespace SquareBand

namespace Strip.Lanes

def partialGram (w b n d k : ℕ) (xs : List ℕ) : List ℕ :=
  finish b n (times w (swap w n d k xs) (extend w b n d xs))

end Strip.Lanes

end SquareBand
