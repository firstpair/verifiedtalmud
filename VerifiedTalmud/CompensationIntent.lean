import VerifiedTalmud.Catalog

namespace Talmud.CompensationIntent
open Catalog
set_option autoImplicit false

def tests (p : Person) (h i a b : Prop) := p=«abaye» ∧ ((a ↔ ¬h) ∧ (b ↔ ¬h ∨ ¬i))

theorem gap (h i a b : Prop) (x : tests «abaye» h i a b) : (b ∧ ¬a ↔ h ∧ ¬i) ∧ (a → b) := by
  unfold tests at *
  grind

theorem infer (h i a b : Prop) (x : tests «abaye» h i a b) (y : ¬b) : h ∧ i ∧ ¬a := by
  unfold tests at *
  grind

end Talmud.CompensationIntent
