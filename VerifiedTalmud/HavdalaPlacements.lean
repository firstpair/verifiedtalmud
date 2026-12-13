import VerifiedTalmud.Catalog

namespace Talmud.HavdalaPlacements
open Catalog

/- SOURCE: Chullin 26b:15–16.
MODELING: Compare the closing-only reading with Rav Sheshet son of Rav Idi's extension to the opening. Assess the particular formula, not recitation of the blessing in general. -/

def closing (p : Person) (beginning : Prop) (ending : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ending ∧ ¬beginning

def both (p : Person) (beginning : Prop) (ending : Prop) := p=«rav-sheshet-b-rav-idi» ∧ beginning ∧ ending

theorem sharedMinimum (beginning : Prop) (ending : Prop) : ending ↔ (closing «rav-yehudah-b-yechezkel» beginning ending ∨ both «rav-sheshet-b-rav-idi» beginning ending) ∧ ¬(closing «rav-yehudah-b-yechezkel» beginning ending ∧ both «rav-sheshet-b-rav-idi» beginning ending) := by
  unfold closing both at *
  grind

theorem effectOfTheRejection (beginning : Prop) (ending : Prop) : ¬both «rav-sheshet-b-rav-idi» beginning ending → (closing «rav-yehudah-b-yechezkel» beginning ending ↔ ending) := by
  unfold closing both at *
  grind

end Talmud.HavdalaPlacements
