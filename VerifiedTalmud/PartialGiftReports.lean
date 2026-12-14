import VerifiedTalmud.Catalog

namespace Talmud.PartialGiftReports
open Catalog
set_option autoImplicit false

def compare (p : Person) (k g c : Prop) := p=«rava» ∧ (g ∧ (c ↔ k))

theorem separation (k g c : Prop) (x : compare «rava» k g c) : (¬(g ↔ c) ↔ ¬k) ∧ (c → g) := by
  unfold compare at *
  grind

theorem standing (k c : Prop) (x : compare «rava» k True c) (y : c) : k ∧ ¬(compare «rava» False True c) ∧ compare «rava» True True True := by
  unfold compare at *
  grind

end Talmud.PartialGiftReports
