import VerifiedTalmud.Catalog

namespace Talmud.StrawScreen
open Catalog
set_option autoImplicit false

def susceptible (p : Person) (usha rest shelter : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ (rest ∨ (usha ∧ ¬shelter))

theorem regional (r s : Prop) :
    susceptible «rabbi-eliezer-b-hyrcanus» True r s ∧ ¬susceptible «rabbi-eliezer-b-hyrcanus» False r s ↔ ¬r ∧ ¬s := by
  unfold susceptible
  grind

theorem decision (r s : Prop) (noConflict : ¬(r ∧ s)) :
    (∀ origin : Prop, ¬susceptible «rabbi-eliezer-b-hyrcanus» origin r s) ↔ s := by
  constructor
  · intro h
    have a := h True
    unfold susceptible at a
    grind
  · unfold susceptible
    grind

end Talmud.StrawScreen
