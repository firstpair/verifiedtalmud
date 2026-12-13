import VerifiedTalmud.Catalog

namespace Talmud.DistantNews
open Catalog
set_option autoImplicit false

def mourning (p : Person) (r : Prop) (d : Nat) := p=«rav-chisda» ∧ r ∧ d=1 ∨ p=«rava» ∧ ¬r ∧ d=1

theorem parallel (a b : Nat) (x : mourning «rav-chisda» True a) (y : mourning «rava» False b) : a=b ∧ a+b<7 := by
  have distinct : «rav-chisda» ≠ «rava» := by decide
  unfold mourning at *
  grind

theorem objection (r : Prop) (d : Nat) (x : mourning «rav-chisda» r d ∨ mourning «rava» r d) : d<7 ∧ d<30 ∧ ¬(7≤d ∨ 30≤d) := by
  have distinct : «rav-chisda» ≠ «rava» := by decide
  unfold mourning at *
  grind

end Talmud.DistantNews
