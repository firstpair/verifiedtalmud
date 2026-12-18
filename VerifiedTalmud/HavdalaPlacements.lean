import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HavdalaPlacements
open Catalog

/- SOURCE: Chullin 26b:15–16.
MODELING: Compare the closing-only reading with Rav Sheshet son of Rav Idi's extension to the opening. Assess the particular formula, not recitation of the blessing in general. -/

def closing (p : Person) (beginning : Prop) (ending : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ending ∧ ¬beginning

def both (p : Person) (beginning : Prop) (ending : Prop) := p=«rav-sheshet-b-rav-idi» ∧ beginning ∧ ending

def attribution15 : List String := ["ובמוצאי", "שבת", "כו':", "היכא", "אמר", "לה", "א\"ר", "יהודה", "בחתימתה", "וכן", "אמר", "ר\"נ", "בחתימתה"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution15.drop 11).take 1 = ["ר\"נ"]) else
  false

theorem sharedMinimum (beginning : Prop) (ending : Prop) : (participant «rav-nachman-b-yaakov» = true) ∧
    (ending ↔ (closing «rav-yehudah-b-yechezkel» beginning ending ∨ both «rav-sheshet-b-rav-idi» beginning ending) ∧ ¬(closing «rav-yehudah-b-yechezkel» beginning ending ∧ both «rav-sheshet-b-rav-idi» beginning ending)) := by
  refine ⟨by decide, ?_⟩
  unfold closing both at *
  grind

theorem effectOfTheRejection (beginning : Prop) (ending : Prop) : (participant «rav-nachman-b-yaakov» = true) ∧
    (¬both «rav-sheshet-b-rav-idi» beginning ending → (closing «rav-yehudah-b-yechezkel» beginning ending ↔ ending)) := by
  refine ⟨by decide, ?_⟩
  unfold closing both at *
  grind

end Talmud.HavdalaPlacements
