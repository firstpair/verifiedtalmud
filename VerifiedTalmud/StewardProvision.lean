import VerifiedTalmud.Catalog

namespace Talmud.StewardProvision
open Catalog
set_option autoImplicit false

def use (p : Person) (t s f r : Prop) := p=«rav-chisda» ∧ ((t → f) ∧ (s → r))

theorem purpose (t s f r : Prop) (h : use «rav-chisda» t s f r) (k : ¬f ∧ ¬r) : ¬t ∧ ¬s := by
  unfold use at *
  grind

theorem action (f r : Prop) : use «rav-chisda» True True f r ↔ use «rav-chisda» True False f r ∧ use «rav-chisda» False True f r := by
  unfold use at *
  grind

end Talmud.StewardProvision
