import VerifiedTalmud.Catalog

namespace Talmud.JethroGenerations
open Catalog
set_option autoImplicit false

def precedence (p : Person) (e h j m : Nat) := p=«rabbi-pappeyas» ∧ (e<h ∧ j<m)

theorem priority (e h j m : Nat) (x : precedence «rabbi-pappeyas» e h j m) : e+j+2≤h+m ∧ ¬(h≤e ∨ m≤j) := by
  unfold precedence at *
  grind

theorem limits (e h j m : Nat) (x : precedence «rabbi-pappeyas» e h j m) : precedence «rabbi-pappeyas» e h (j+h) (m+h) ∧ precedence «rabbi-pappeyas» (e+m) (h+m) j m := by
  unfold precedence at *
  grind

end Talmud.JethroGenerations
