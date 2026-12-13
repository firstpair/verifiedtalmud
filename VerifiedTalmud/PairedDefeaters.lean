import VerifiedTalmud.Catalog

namespace Talmud.PairedDefeaters
open Catalog
set_option autoImplicit false

def fits (p : Person) (s t : Prop) := (p=«rabbi-yishmael-b-elisha» ∧ ¬s) ∨ (p=«rabbi-akiva» ∧ ¬t)

theorem reject (s t : Prop) : ¬fits «rabbi-yishmael-b-elisha» s t ∧ ¬fits «rabbi-akiva» s t ↔ s ∧ t := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold fits at *
  grind

theorem partialFit (s t : Prop) : fits «rabbi-akiva» s t ∧ ¬fits «rabbi-yishmael-b-elisha» s t ↔ s ∧ ¬t := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold fits at *
  grind

end Talmud.PairedDefeaters
