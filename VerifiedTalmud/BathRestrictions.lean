import VerifiedTalmud.Catalog

namespace Talmud.BathRestrictions
open Catalog
set_option autoImplicit false

def screen (p : Person) (b i a : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((a → b) ∧ (i → ¬a))

theorem both (b i a : Prop) (h : screen «rabbi-yehoshua-b-levi» b i a) (x : a) : b ∧ ¬i := by
  unfold screen at *
  grind

theorem status (a : Prop) (x : screen «rabbi-yehoshua-b-levi» True True a) : ¬a ∧ screen «rabbi-yehoshua-b-levi» False True a := by
  unfold screen at *
  grind

end Talmud.BathRestrictions
