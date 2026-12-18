import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25b:7–8. DISPUTE The proposed wedding canopy in a sukkah. Compare the reasons offered for declining the arrangement. -/
namespace Talmud.WeddingSukkaObjections
open Catalog

def objection (p : Person) (traffic : Bool) := p = «rava» ∨ (p = «abaye» ∧ traffic = false)

def attribution7 : List String := ["וא\"ר", "אבא", "בר", "זבדא", "אמר", "רב", "חתן", "והשושבינין", "וכל", "בני", "החופה", "פטורין", "מן", "הסוכה", "כל", "שבעה", "מ\"ט", "משום", "דבעו", "למיחדי", "וליכלו", "בסוכה", "וליחדו", "בסוכה", "אין", "שמחה", "אלא", "בחופה", "וליכלו", "בסוכה", "וליחדו", "בחופה", "אין", "שמחה", "אלא", "במקום", "סעודה"]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((attribution7.drop 0).take 4 = ["וא\"ר", "אבא", "בר", "זבדא"]) else
  if p = «rav» then decide ((attribution7.drop 4).take 3 = ["אמר", "רב", "חתן"]) else
  false

theorem separate (t : Bool) :
    (participant «rebbi-abba-b-zavida» = true ∧
     participant «rav» = true) ∧
    ((objection «rava» t ∧ ¬objection «abaye» t) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  simp [objection,show «abaye» ≠ «rava» by decide]

theorem together (t : Bool) :
    (objection «rava» t ∧ objection «abaye» t) ↔ t = false := by
  simp [objection,show «abaye» ≠ «rava» by decide]

end Talmud.WeddingSukkaObjections
