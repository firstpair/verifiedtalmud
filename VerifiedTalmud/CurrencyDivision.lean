import VerifiedTalmud.Catalog

namespace Talmud.CurrencyDivision
open Catalog

/- SOURCE: Kiddushin 11a:9–10.
MODELING: Use disjoint coinage standards for the initially stated generalization transmitted by Rav Yehuda. The following challenge is left open. -/

def account (p : Person) (torah : Prop) (rabbinic : Prop) (tyrian : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (torah → tyrian) ∧ (rabbinic → ¬tyrian)

theorem conflictingSources (torah : Prop) (rabbinic : Prop) (tyrian : Prop) : account «rav-yehudah-b-yechezkel» torah rabbinic tyrian → ¬(torah ∧ rabbinic) := by
  unfold account at *
  grind

theorem reverseClassification (torah : Prop) (rabbinic : Prop) (tyrian : Prop) : account «rav-yehudah-b-yechezkel» torah rabbinic tyrian → torah ∨ rabbinic → ((tyrian ↔ torah) ∧ (¬tyrian ↔ rabbinic)) := by
  unfold account at *
  grind

end Talmud.CurrencyDivision
