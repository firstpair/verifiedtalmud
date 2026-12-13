import VerifiedTalmud.Catalog

namespace Talmud.CupAdornments
open Catalog
set_option autoImplicit false

def adorn (p : Person) (s c : Prop) := p=«rav-yehudah-b-yechezkel» ∧ s ∨ p=«rav-chisda» ∧ c

theorem intersection (s c : Prop) : (adorn «rav-yehudah-b-yechezkel» s c ∧ adorn «rav-chisda» s c) ↔ s ∧ c := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-chisda» := by decide
  unfold adorn at *
  grind

theorem separate (s c : Prop) : (¬(adorn «rav-yehudah-b-yechezkel» s c ↔ adorn «rav-chisda» s c)) ↔ (s ∧ ¬c) ∨ (c ∧ ¬s) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-chisda» := by decide
  unfold adorn at *
  grind

end Talmud.CupAdornments
