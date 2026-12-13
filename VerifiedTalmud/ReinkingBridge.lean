import VerifiedTalmud.Catalog

namespace Talmud.ReinkingBridge
open Catalog
set_option autoImplicit false

def transfer (p : Person) (s w a : Prop) := p=«rav-chisda» ∧ ((s → w) ∧ (w → a))

theorem reject (s w a : Prop) (x : transfer «rav-chisda» s w a) (n : ¬a) : ¬s ∧ ¬w := by
  unfold transfer at *
  grind

theorem scope : ¬transfer «rav-chisda» True True False ∧ transfer «rav-chisda» False True True := by
  unfold transfer at *
  grind

end Talmud.ReinkingBridge
