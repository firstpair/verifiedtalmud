import VerifiedTalmud.Catalog

namespace Talmud.NutsAndEvasion
open Catalog
set_option autoImplicit false

def comparison (p : Person) (i d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬d ∨ p=«rabbi-yose-b-chalafta» ∧ (d ↔ ¬i)

theorem intersection (i d : Prop) : (comparison «rabbi-yehudah-b-ilai» i d ∧ comparison «rabbi-yose-b-chalafta» i d) ↔ i ∧ ¬d := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold comparison at *
  grind

theorem incentive (d : Prop) : (comparison «rabbi-yose-b-chalafta» True d ∧ ¬comparison «rabbi-yose-b-chalafta» False d) ↔ (comparison «rabbi-yehudah-b-ilai» True d ∧ comparison «rabbi-yehudah-b-ilai» False d) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold comparison at *
  grind

end Talmud.NutsAndEvasion
