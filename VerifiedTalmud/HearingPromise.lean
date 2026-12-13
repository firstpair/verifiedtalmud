import VerifiedTalmud.Catalog

namespace Talmud.HearingPromise
open Catalog

/- SOURCE: Sanhedrin 8a:4.
MODELING: Nahman bar Isaac distinguishes Moses’ undertaking to hear from a guarantee of existing knowledge. -/

def strong (knows : Prop) (hears : Prop) := hears → knows

def reply (p : Person) (knows : Prop) (learns : Prop) (hears : Prop) := p=«rav-nahman-b-yitzhak» ∧ (hears → knows ∨ learns)

theorem actualReferral (knows : Prop) (learns : Prop) (hears : Prop) : hears → ¬knows → (reply «rav-nahman-b-yitzhak» knows learns hears ∧ ¬strong knows hears ↔ learns) := by
  unfold strong reply at *
  grind

theorem agreementWithoutLearning (knows : Prop) (learns : Prop) (hears : Prop) : ¬learns → (reply «rav-nahman-b-yitzhak» knows learns hears ↔ strong knows hears) := by
  unfold strong reply at *
  grind

end Talmud.HearingPromise
