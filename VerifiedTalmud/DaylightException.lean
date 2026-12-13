import VerifiedTalmud.Catalog

namespace Talmud.DaylightException
open Catalog
set_option autoImplicit false

def grounds (p : Person) (d s c : Prop) := p=«rava» ∧ (d ∨ (s ∧ c))

theorem dependence (d s c : Prop) (h : grounds «rava» d s c) (x : ¬d) : s ∧ c ∧ ¬grounds «rava» d False c := by
  unfold grounds at *
  grind

theorem uniform (d : Prop) : (∀ s c, grounds «rava» d s c) ↔ d := by
  unfold grounds at *
  constructor
  · intro h
    have := h False False
    grind
  · grind

end Talmud.DaylightException
