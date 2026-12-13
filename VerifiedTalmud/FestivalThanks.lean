import VerifiedTalmud.Catalog

namespace Talmud.FestivalThanks
open Catalog
set_option autoImplicit false

def grace (p : Person) (m t j : Prop) := p=«rav-huna» ∧ ((m ↔ t ∨ j) ∧ (m → t) ∧ ¬(t ∧ j))

theorem placement (m t j : Prop) (x : grace «rav-huna» m t j) : (m ↔ t) ∧ ¬j := by
  unfold grace at *
  grind

theorem options (t j : Prop) : (grace «rav-huna» True t j ∨ grace «rav-huna» False t j) ↔ ¬j := by
  unfold grace at *
  grind

end Talmud.FestivalThanks
