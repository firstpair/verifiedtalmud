import VerifiedTalmud.Catalog

namespace Talmud.FragranceReading
open Catalog
set_option autoImplicit false

def compatibility (p : Person) (s w f : Prop) := p=«rava» ∧ (s ∧ (w → f))

theorem retained (s w f : Prop) (x : compatibility «rava» s w f) (h : w) : s ∧ f ∧ ¬(s → ¬f) := by
  unfold compatibility at *
  grind

theorem notConverse (s w : Prop) : (compatibility «rava» s w True ∧ compatibility «rava» s w False) ↔ s ∧ ¬w := by
  unfold compatibility at *
  grind

end Talmud.FragranceReading
