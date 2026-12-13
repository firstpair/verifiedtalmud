import VerifiedTalmud.Catalog

namespace Talmud.ChangedFleece
open Catalog
set_option autoImplicit false

def necessary (p : Person) (c t l : Prop) := (p=«rav-pappa» ∧ (t → ¬c)) ∨ (p=«rav-nahman-b-yitzhak» ∧ (l → ¬c))

theorem both (c t l : Prop) (a : necessary «rav-pappa» c t l) (b : necessary «rav-nahman-b-yitzhak» c t l) : ((t ∨ l) → ¬c) ∧ (c → ¬t ∧ ¬l) := by
  have distinct : «rav-pappa» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold necessary at *
  grind

theorem limits (t l : Prop) : necessary «rav-pappa» False t l ∧ necessary «rav-nahman-b-yitzhak» False t l := by
  have distinct : «rav-pappa» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold necessary at *
  grind

end Talmud.ChangedFleece
