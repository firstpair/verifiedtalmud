import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DivergentOutdoorReports
open Catalog

/- SOURCE: Yoma 63a:7–10.
MODELING: Compare Dimi and Ravin's versions of Jeremiah reporting Johanan for the rest of the year. Record liability by original or changed designation without harmonizing the transmissions. -/

def dimi (p : Person) (ownLiable : Prop) (otherLiable : Prop) := p=«rav-dimi» ∧ ¬ownLiable ∧ ¬otherLiable

def ravinReport (p : Person) (ownLiable : Prop) (otherLiable : Prop) := p=«ravin» ∧ ownLiable ∧ otherLiable

def attribution7 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "ר'", "ירמיה", "אמר", "ר'", "יוחנן", "פסח", "ששחטו", "בחוץ", "בשאר", "ימות", "השנה", "בין", "לשמו", "בין", "שלא", "לשמו", "פטור"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution7.drop 5).take 2 = ["ר'", "ירמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 8).take 2 = ["ר'", "יוחנן"]) else
  false

theorem sharedInvariance (ownLiable : Prop) (otherLiable : Prop) : (participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((dimi «rav-dimi» ownLiable otherLiable ∨ ravinReport «ravin» ownLiable otherLiable) ↔ (ownLiable ↔ otherLiable)) := by
  refine ⟨by decide, ?_⟩
  unfold dimi ravinReport at *
  grind

theorem oneDatumDecides (ownLiable : Prop) (otherLiable : Prop) : (participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((dimi «rav-dimi» ownLiable otherLiable ∨ ravinReport «ravin» ownLiable otherLiable) → (otherLiable ↔ ravinReport «ravin» ownLiable otherLiable) ∧ (¬otherLiable ↔ dimi «rav-dimi» ownLiable otherLiable)) := by
  refine ⟨by decide, ?_⟩
  unfold dimi ravinReport at *
  grind

end Talmud.DivergentOutdoorReports
