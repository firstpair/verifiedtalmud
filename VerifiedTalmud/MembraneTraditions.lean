import VerifiedTalmud.Catalog

namespace Talmud.MembraneTraditions
open Catalog
set_option autoImplicit false

def version (p : Person) (r u i : Prop) := p=«rav» ∧ (u ∧ (r → i))

theorem gap (u i : Prop) : (version «rav» False u i ∧ ¬ version «rav» True u i) ↔ u ∧ ¬i := by
  unfold version at *
  grind

theorem test (r i : Prop) : (version «rav» r True i ∧ ¬ version «rav» r True False) ↔ r ∧ i := by
  unfold version at *
  grind

end Talmud.MembraneTraditions
