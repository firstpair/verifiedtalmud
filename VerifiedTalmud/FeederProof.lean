import VerifiedTalmud.Catalog

namespace Talmud.FeederProof
open Catalog
set_option autoImplicit false

def causes (p : Person) (s f w : Prop) := p=«abaye» ∧ ((w ↔ s ∨ f))

theorem indeterminate (s : Prop) : (causes «abaye» s False True ∧ causes «abaye» s True True) ↔ s := by
  unfold causes at *
  grind

theorem test (s f w : Prop) (a : causes «abaye» s f w) (k : ¬s) : (w ↔ f) ∧ (¬w ↔ ¬f) := by
  unfold causes at *
  grind

end Talmud.FeederProof
