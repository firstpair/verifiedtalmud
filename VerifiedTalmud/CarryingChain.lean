import VerifiedTalmud.Catalog

namespace Talmud.CarryingChain
open Catalog
set_option autoImplicit false

def chain (p : Person) (b a d : Prop) := p=«rav-pappa» ∧ (b → a) ∧ (a → d)

theorem compose (b a d : Prop) (h : chain «rav-pappa» b a d) : (b → d) ∧ (¬d → ¬b) := by
  unfold chain at *
  grind

theorem limit (b d : Prop) : chain «rav-pappa» b True d ∧ chain «rav-pappa» b False d ↔ ¬b ∧ d := by
  unfold chain at *
  grind

end Talmud.CarryingChain
