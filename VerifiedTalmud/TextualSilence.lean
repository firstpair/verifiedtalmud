import VerifiedTalmud.Catalog

namespace Talmud.TextualSilence
open Catalog
set_option autoImplicit false

def omission (p : Person) (e w r : Prop) := p=«rav-ashi» ∧ ((e ↔ w ∧ ¬r))

theorem silence (w r : Prop) : omission «rav-ashi» False w r ↔ ¬w ∨ r := by
  unfold omission at *
  grind

theorem rival : omission «rav-ashi» False True True ∧ omission «rav-ashi» False False True ∧ ¬omission «rav-ashi» False True False := by
  unfold omission at *
  grind

end Talmud.TextualSilence
