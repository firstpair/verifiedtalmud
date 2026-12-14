import VerifiedTalmud.Catalog

namespace Talmud.PotentialSusceptibility
open Catalog
set_option autoImplicit false

def route (p : Person) (a d m : Prop) := p=«abaye» ∧ (m ↔ a ∨ d) ∨ p=«rava» ∧ (m ↔ a ∨ ¬d)

theorem split (a d m : Prop) (y : m ∧ ¬a) : (route «abaye» a d m ↔ d) ∧ (route «rava» a d m ↔ ¬d) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold route at *
  grind

theorem coincide (a d m : Prop) : (route «abaye» a d m ∧ route «rava» a d m) ↔ a ∧ m := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold route at *
  grind

end Talmud.PotentialSusceptibility
