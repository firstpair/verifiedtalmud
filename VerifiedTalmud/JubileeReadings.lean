import VerifiedTalmud.Catalog

namespace Talmud.JubileeReadings
open Catalog
set_option autoImplicit false

def recites (p : Person) (f s : Prop) := p=«rav-chisda» ∧ (f ∨ s)

theorem test (f s : Prop) : (recites «rav-chisda» f s ∧ ¬recites «rav-chisda» f (¬s)) ↔ ¬f ∧ s := by
  unfold recites at *
  grind

theorem separate (f g s : Prop) : (recites «rav-chisda» f s ∧ ¬recites «rav-chisda» g s) ↔ f ∧ ¬g ∧ ¬s := by
  unfold recites at *
  grind

end Talmud.JubileeReadings
