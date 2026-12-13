import VerifiedTalmud.Catalog

namespace Talmud.SingleBedBarrier
open Catalog

/- SOURCE: Shabbat 13b:1.
MODELING: Test compatibility of Rav Dimi's single bed report and the western report of a separating garment. Assume the garment prevents direct contact, without adjudicating the underlying prohibition. -/

def bed (p : Person) (oneBed : Prop) := p=«rav-dimi» ∧ oneBed

def separation (barrier : Prop) (contact : Prop) := barrier ∧ (barrier → ¬contact)

theorem inferenceFromProximityFails (oneBed : Prop) (barrier : Prop) (contact : Prop) : bed «rav-dimi» oneBed → separation barrier contact → ¬(oneBed → contact) := by
  unfold bed separation at *
  grind

theorem locatingTheConflict (oneBed : Prop) (barrier : Prop) (contact : Prop) : bed «rav-dimi» oneBed → contact → ¬separation barrier contact ∧ ¬(barrier ∧ (barrier → ¬contact)) ∧ oneBed := by
  unfold bed separation at *
  grind

end Talmud.SingleBedBarrier
