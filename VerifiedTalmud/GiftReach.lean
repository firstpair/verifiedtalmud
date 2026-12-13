import VerifiedTalmud.Catalog

namespace Talmud.GiftReach
open Catalog
set_option autoImplicit false

def ground (p : Person) (g a : Prop) := p=«rav-pappa» ∧ (g ∨ a)

theorem difference (a : Prop) : ground «rav-pappa» True a ∧ ¬ground «rav-pappa» False a ↔ ¬a := by
  unfold ground at *
  grind

theorem converse (g a : Prop) (h : ground «rav-pappa» g a) : (¬a → g) ∧ (¬g → a) ∧ (¬a → ¬ground «rav-pappa» False a) := by
  unfold ground at *
  grind

end Talmud.GiftReach
