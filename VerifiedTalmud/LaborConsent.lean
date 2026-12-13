import VerifiedTalmud.Catalog

namespace Talmud.LaborConsent
open Catalog
set_option autoImplicit false

def labor (p : Person) (o a w : Prop) := p=«rav-pappa» ∧ ((o → a) ∧ (a → w))

theorem separation (o a w : Prop) (x : labor «rav-pappa» o a w) : (¬(o ↔ w) ↔ ¬o ∧ w) ∧ (o → w) := by
  unfold labor at *
  grind

theorem middle (o w : Prop) : (labor «rav-pappa» o True w ∧ labor «rav-pappa» o False w) ↔ ¬o ∧ w := by
  unfold labor at *
  grind

end Talmud.LaborConsent
