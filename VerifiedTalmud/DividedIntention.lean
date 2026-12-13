import VerifiedTalmud.Catalog

namespace Talmud.DividedIntention
open Catalog
set_option autoImplicit false

def split (p : Person) (s m : Prop) := p=«abaye» ∧ (s → m) ∨ p=«rava» ∧ ¬m

theorem contrast (s m : Prop) : split «abaye» s m ∧ split «rava» s m ↔ ¬s ∧ ¬m := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold split at *
  grind

theorem reply (s : Prop) : split «abaye» s False ∧ split «rava» s False ↔ ¬s := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold split at *
  grind

end Talmud.DividedIntention
