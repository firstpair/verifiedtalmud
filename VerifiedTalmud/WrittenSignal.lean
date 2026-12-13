import VerifiedTalmud.Catalog

namespace Talmud.WrittenSignal
open Catalog
set_option autoImplicit false

def admissible (p : Person) (o e w : Prop) := p=«abaye» ∧ o ∨ p=«rav-sheshet» ∧ (o ∨ e ∧ w)

theorem difference (o e w : Prop) : (admissible «rav-sheshet» o e w ∧ ¬admissible «abaye» o e w) ↔ ¬o ∧ e ∧ w := by
  have distinct : «abaye» ≠ «rav-sheshet» := by decide
  unfold admissible at *
  grind

theorem necessity (o w : Prop) (x : ¬admissible «abaye» o False w) : (admissible «rav-sheshet» o True w ↔ w) ∧ ¬admissible «rav-sheshet» o False w := by
  have distinct : «abaye» ≠ «rav-sheshet» := by decide
  unfold admissible at *
  grind

end Talmud.WrittenSignal
