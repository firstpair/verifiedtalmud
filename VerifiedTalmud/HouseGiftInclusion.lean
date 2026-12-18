import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HouseGiftInclusion
open Catalog
set_option autoImplicit false

def route (p : Person) (g e : Prop) := p=«rav-pappa» ∧ (¬g ∨ e)

def attribution13 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "כמאן", "דלא", "כר\"מ", "דאי", "כר\"מ", "האמר", "מתנה", "אינה", "כמכר", "א\"ר", "פפא", "אפילו", "תימא", "ר\"מ", "שאני", "הכא", "דרבי", "רחמנא", "לצמיתות"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution13.drop 17).take 2 = ["תימא", "ר\"מ"]) else
  false

theorem exception (g : Prop) : (participant «rabbi-meir» = true) ∧
    ((route «rav-pappa» g True ∧ ¬route «rav-pappa» g False) ↔ g) := by
  refine ⟨by decide, ?_⟩
  unfold route at *
  grind

theorem locality (g e : Prop) (x : route «rav-pappa» g e) (y : ¬route «rav-pappa» g False) : (participant «rabbi-meir» = true) ∧
    (g ∧ e ∧ route «rav-pappa» False False) := by
  refine ⟨by decide, ?_⟩
  unfold route at *
  grind

end Talmud.HouseGiftInclusion
