import VerifiedTalmud.Catalog

namespace Talmud.BrokenSeal
open Catalog
set_option autoImplicit false

def useCase (p : Person) (g s : Prop) := p=«rav» ∧ (g ∨ s)

theorem decisive (g s : Prop) : (useCase «rav» g s ∧ ¬useCase «rav» False s) ↔ g ∧ ¬s := by
  unfold useCase at *
  grind

theorem reverse (g s : Prop) (x : useCase «rav» g s) : (¬useCase «rav» g False → s) ∧ (¬useCase «rav» False s → g) ∧ ¬useCase «rav» False False := by
  unfold useCase at *
  grind

end Talmud.BrokenSeal
