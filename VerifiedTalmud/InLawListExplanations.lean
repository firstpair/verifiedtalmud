import VerifiedTalmud.Catalog

namespace Talmud.InLawListExplanations
open Catalog
set_option autoImplicit false

def needed (p : Person) (m f : Prop) := f ∧ (m ↔ p=«rava»)

theorem difference (m f n : Prop) (x : needed «abaye» m f) (y : needed «rava» n f) : ¬m ∧ n ∧ f := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold needed at *
  grind

theorem joint (m f : Prop) : (needed «abaye» m f ∨ needed «rava» m f) ↔ f := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold needed at *
  grind

end Talmud.InLawListExplanations
