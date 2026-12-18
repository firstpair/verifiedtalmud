import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WallContact
open Catalog

/- SOURCE: Chullin 48a:2.
MODELING: Naḥman distinguishes a simple adhesion from one with growths. Contrast the competing view treating either as cause for concern. Only the threshold for inquiry is modeled. -/

def wallContact (p : Person) (adhesion : Prop) (growth : Prop) := p=«rav-nachman-b-yaakov» ∧ (adhesion ∧ growth)

def attribution2 : List String := ["אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "ריאה", "הסמוכה", "לדופן", "אין", "חוששין", "לה", "העלתה", "צמחים", "חוששין", "לה", "מר", "יהודה", "משמיה", "דאבימי", "אמר", "אחד", "זה", "ואחד", "זה", "חוששין", "לה"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((attribution2.drop 1).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «mar-yehuda» then decide ((attribution2.drop 18).take 2 = ["מר", "יהודה"]) else
  if p = «avimi» then decide ((attribution2.drop 21).take 1 = ["דאבימי"]) else
  false

theorem criterion (adhesion : Prop) (growth : Prop) : (participant «rav-yosef-bar-minyumi» = true ∧
     participant «mar-yehuda» = true ∧
     participant «avimi» = true) ∧
    (adhesion ∧ ¬wallContact «rav-nachman-b-yaakov» adhesion growth ↔ adhesion ∧ ¬growth) := by
  refine ⟨by decide, ?_⟩
  unfold wallContact at *
  grind

theorem consequence (adhesion : Prop) : (participant «rav-yosef-bar-minyumi» = true ∧
     participant «mar-yehuda» = true ∧
     participant «avimi» = true) ∧
    (wallContact «rav-nachman-b-yaakov» adhesion True ∧ ¬wallContact «rav-nachman-b-yaakov» adhesion False ↔ adhesion) := by
  refine ⟨by decide, ?_⟩
  unfold wallContact at *
  grind

end Talmud.WallContact
