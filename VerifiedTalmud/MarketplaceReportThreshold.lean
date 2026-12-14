import VerifiedTalmud.Catalog

namespace Talmud.MarketplaceReportThreshold
open Catalog
set_option autoImplicit false

def separation (p : Person) (c g : Prop) := c ∧ (p=«rabbi-meir» ∨ (p=«rabbi-akiva» ∧ g))

theorem narrower (c g : Prop) (x : separation «rabbi-akiva» c g) : separation «rabbi-meir» c g ∧ g := by
  have distinct : «rabbi-meir» ≠ «rabbi-akiva» := by decide
  unfold separation at *
  grind

theorem boundary (c g : Prop) : (separation «rabbi-meir» c g ∧ ¬separation «rabbi-akiva» c g) ↔ c ∧ ¬g := by
  have distinct : «rabbi-meir» ≠ «rabbi-akiva» := by decide
  unfold separation at *
  grind

end Talmud.MarketplaceReportThreshold
