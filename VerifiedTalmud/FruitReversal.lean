import VerifiedTalmud.Catalog

namespace Talmud.FruitReversal
open Catalog

/- SOURCE: Berakhot 44a:16–17.
MODELING: Use the final reversal after Nahman bar Isaac’s challenge. Model the matching assumption that the possessive wording tracks fruits of the Land rather than the speaker’s location alone. -/

def corrected (p : Person) (localFruit : Prop) (possessive : Prop) := p=«rav-nahman-b-yitzhak» ∧ (possessive ↔ localFruit)

def prior (localFruit : Prop) (possessive : Prop) := (possessive ↔ ¬localFruit)

theorem exclusiveReadings (localFruit : Prop) (possessive : Prop) : corrected «rav-nahman-b-yitzhak» localFruit possessive ↔ ¬prior localFruit possessive := by
  unfold corrected prior at *
  grind

theorem reversalOperation (localFruit : Prop) (possessive : Prop) : prior localFruit possessive ↔ corrected «rav-nahman-b-yitzhak» localFruit (¬possessive) := by
  unfold corrected prior at *
  grind

end Talmud.FruitReversal
