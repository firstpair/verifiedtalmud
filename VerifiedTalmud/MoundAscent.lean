import VerifiedTalmud.Catalog

namespace Talmud.MoundAscent
open Catalog
set_option autoImplicit false

def qualifies (p : Person) (a b c d : Nat) :=
  (p = «rav» ∨ p = «rabbi-hanina-b-gamliel») ∧ 10 ≤ a+b+c+d

theorem steepPart (a b c d : Nat) (h : qualifies «rav» a b c d) :
    (3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨ 3 ≤ d) ∧
    qualifies «rabbi-hanina-b-gamliel» d c b a := by
  have distinct : «rav» ≠ «rabbi-hanina-b-gamliel» := by decide
  unfold qualifies at *
  grind

theorem lastCubit (a b c d : Nat) (short : a+b+c < 10) :
    (qualifies «rabbi-hanina-b-gamliel» a b c (d+1) ∧
      ¬qualifies «rav» a b c d) ↔ d = 9 - (a+b+c) := by
  have distinct : «rav» ≠ «rabbi-hanina-b-gamliel» := by decide
  unfold qualifies at *
  grind

end Talmud.MoundAscent
