import VerifiedTalmud.Catalog

namespace Talmud.OnsetAccounts
open Catalog
set_option autoImplicit false

def onset (p : Person) (a b t : Nat) := p=«abaye» ∧ a≤t ∨ p=«rav-huna-b-r-yehoshua» ∧ b≤t

theorem interval (a b t : Nat) : (onset «abaye» a b t ∧ ¬onset «rav-huna-b-r-yehoshua» a b t) ↔ a≤t ∧ t<b := by
  have distinct : «abaye» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold onset at *
  grind

theorem agree (a b t : Nat) (h : a≤t ∧ b≤t) : onset «abaye» a b t ∧ onset «rav-huna-b-r-yehoshua» a b t := by
  have distinct : «abaye» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold onset at *
  grind

end Talmud.OnsetAccounts
