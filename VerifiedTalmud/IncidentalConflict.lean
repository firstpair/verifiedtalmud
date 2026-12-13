import VerifiedTalmud.Catalog

namespace Talmud.IncidentalConflict
open Catalog
set_option autoImplicit false

def inference (p : Person) (h i b : Prop) := p=«rava» ∧ ((h → i) ∧ (b → ¬i))

theorem tension (h i b : Prop) (x : inference «rava» h i b) (a : b) : ¬h ∧ ¬i := by
  unfold inference at *
  grind

theorem scope : inference «rava» False False True ∧ inference «rava» False True False := by
  unfold inference at *
  grind

end Talmud.IncidentalConflict
