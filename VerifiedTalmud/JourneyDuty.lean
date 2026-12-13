import VerifiedTalmud.Catalog

namespace Talmud.JourneyDuty
open Catalog
set_option autoImplicit false

def restart (p : Person) (m s : Prop) := p=«rav-nahman-b-yitzhak» ∧ (m ∧ ¬s)

theorem difference (m s : Prop) : (m ∧ ¬restart «rav-nahman-b-yitzhak» m s) ↔ m ∧ s := by
  unfold restart at *
  grind

theorem service (m s : Prop) : (¬restart «rav-nahman-b-yitzhak» m s ∧ ¬restart «rav-nahman-b-yitzhak» m (¬s)) ↔ ¬m := by
  unfold restart at *
  grind

end Talmud.JourneyDuty
