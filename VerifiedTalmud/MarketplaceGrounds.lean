import VerifiedTalmud.Catalog

namespace Talmud.MarketplaceGrounds
open Catalog
set_option autoImplicit false

def grounds (p : Person) (m c a : Prop) := p=«rav» ∧ (m ∨ c ∨ ¬a)

theorem arrangement (m c : Prop) : (grounds «rav» m c False ∧ ¬grounds «rav» m c True) ↔ ¬m ∧ ¬c := by
  unfold grounds at *
  grind

theorem venue (c a : Prop) : (grounds «rav» True c a ∧ ¬grounds «rav» False c a) ↔ a ∧ ¬c := by
  unfold grounds at *
  grind

end Talmud.MarketplaceGrounds
