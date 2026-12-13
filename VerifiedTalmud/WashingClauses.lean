import VerifiedTalmud.Catalog

namespace Talmud.WashingClauses
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (f : Prop) := p=«rava» ∧ f

theorem readings (f : Prop) : (ordinary «rava» f ∧ ¬ordinary «rav-yehudah-b-yechezkel» f) ↔ f := by
  have distinct : «rava» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold ordinary at *
  grind

theorem day (f : Prop) (h : ordinary «rava» f) : ¬ordinary «rava» (¬f) ∧ ¬ordinary «rav-yehudah-b-yechezkel» (¬f) := by
  have distinct : «rava» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold ordinary at *
  grind

end Talmud.WashingClauses
