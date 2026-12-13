import VerifiedTalmud.Catalog

namespace Talmud.FittingAfterOil
open Catalog
set_option autoImplicit false

def applyOil (p : Person) (o i : Nat) := p=«rabbi-chiyya» ∧ (o<i)

theorem transfer (o i j : Nat) (h : applyOil «rabbi-chiyya» o i) (k : ¬applyOil «rabbi-chiyya» o j) : j≤o ∧ j<i := by
  unfold applyOil at *
  grind

theorem boundary (o i : Nat) : (applyOil «rabbi-chiyya» o (i+1) ∧ ¬applyOil «rabbi-chiyya» o i) ↔ o=i := by
  unfold applyOil at *
  grind

end Talmud.FittingAfterOil
