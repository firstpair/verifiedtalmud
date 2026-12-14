import VerifiedTalmud.Catalog

namespace Talmud.SeventhYearCrossing
open Catalog
set_option autoImplicit false

def crossing (p : Person) (a b : Nat) := p=«rabbi-akiva» ∧ (a<7 ∧ b=7 ∨ a=7 ∧ 7<b)

theorem span (a b : Nat) (x : crossing «rabbi-akiva» a b) : a<b ∧ ¬(a<7 ∧ 7<b) := by
  unfold crossing at *
  grind

theorem join (a b c : Nat) (x : crossing «rabbi-akiva» a b) (y : crossing «rabbi-akiva» b c) : b=7 ∧ a<7 ∧ 7<c ∧ ¬(crossing «rabbi-akiva» a c) := by
  unfold crossing at *
  grind

end Talmud.SeventhYearCrossing
