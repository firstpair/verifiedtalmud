import VerifiedTalmud.Catalog

namespace Talmud.AudienceRulings
open Catalog
set_option autoImplicit false

def audience (p : Person) (l f : Prop) := p=«rav» ∧ (¬l ∧ f)

theorem different (l f : Prop) : (audience «rav» False f ∧ ¬audience «rav» l f) ↔ l ∧ f := by
  unfold audience at *
  grind

theorem exclusion (l f : Prop) (x : ¬audience «rav» False f) : ¬f ∧ ¬audience «rav» l f := by
  unfold audience at *
  grind

end Talmud.AudienceRulings
