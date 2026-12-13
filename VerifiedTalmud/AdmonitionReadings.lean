import VerifiedTalmud.Catalog

namespace Talmud.AdmonitionReadings
open Catalog

/- SOURCE: Shabbat 119b:8–9.
MODELING: Test coexistence of three homiletic explanations of Jerusalem's fall as necessary conditions. Do not infer sufficiency or select among the readings. -/

def ullaCase (p : Person) (fall : Prop) (shame : Prop) := p=«ulla» ∧ (fall → ¬shame)

def rebuke (fall : Prop) (correction : Prop) := fall → ¬correction

def scholars (p : Person) (fall : Prop) (disrespect : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (fall → disrespect)

theorem jointReading (fall : Prop) (shame : Prop) (correction : Prop) (disrespect : Prop) : fall → (ullaCase «ulla» fall shame ∧ rebuke fall correction ∧ scholars «rav-yehudah-b-yechezkel» fall disrespect ↔ ¬shame ∧ ¬correction ∧ disrespect) := by
  unfold ullaCase rebuke scholars at *
  grind

theorem directionMatters (shame : Prop) (correction : Prop) (disrespect : Prop) : ¬shame → ¬correction → disrespect → ullaCase «ulla» False shame ∧ rebuke False correction ∧ scholars «rav-yehudah-b-yechezkel» False disrespect := by
  unfold ullaCase rebuke scholars at *
  grind

end Talmud.AdmonitionReadings
