import VerifiedTalmud.Catalog

namespace Talmud.ClothQualification
open Catalog
set_option autoImplicit false

def scope (p : Person) (c i : Prop) := c ∨ (p=«rava» ∧ i)

theorem gap (c i : Prop) : (scope «rava» c i ∧ ¬scope «abaye» c i) ↔ ¬c ∧ i := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold scope at *
  grind

theorem same (c : Prop) : (scope «abaye» c True ↔ scope «rava» c True) ↔ c := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold scope at *
  grind

end Talmud.ClothQualification
