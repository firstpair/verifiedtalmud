import VerifiedTalmud.Catalog

namespace Talmud.YoseLetters
open Catalog
set_option autoImplicit false

def attributed (p : Person) (wed thu fri : Nat) :=
  (p = «rabbi-yose-hakohen» ∨ p = «rabbi-yosei-the-hasid») ∧ wed+thu+fri = 0

theorem variants (w t f : Nat) :
    attributed «rabbi-yose-hakohen» w t f ↔ attributed «rabbi-yosei-the-hasid» w t f := by
  simp [attributed]

theorem stricter (w t f : Nat) :
    f = 0 ∧ ¬attributed «rabbi-yosei-the-hasid» w t f ↔ f = 0 ∧ (0 < w ∨ 0 < t) := by
  simp [attributed]
  omega

end Talmud.YoseLetters
