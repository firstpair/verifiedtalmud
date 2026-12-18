import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SatireException
open Catalog

/- SOURCE: Megillah 25b:17.
MODELING: Rav Nahman’s exception concerns the target of each mockery. A pair passes only when each passes. -/

def pair (p : Person) (firstIdol : Prop) (secondIdol : Prop) := p=«rav-nachman-b-yaakov» ∧ firstIdol ∧ secondIdol

def attribution17 : List String := ["אמר", "רב", "נחמן", "כל", "ליצנותא", "אסירא", "בר", "מליצנותא", "דעבודת", "כוכבים", "דשריא", "דכתיב", "(ישעיהו", "מו,", "א)", "כרע", "בל", "קרס", "נבו", "וכתיב", "(ישעיהו", "מו,", "ב)", "קרסו", "כרעו", "יחדיו", "לא", "יכלו", "מלט", "משא", "וגו'", "ר'", "ינאי", "אמר", "מהכא", "(הושע", "י,", "ה)", "לעגלות", "בית", "און", "יגורו", "שכן", "שומרון", "כי", "אבל", "עליו", "עמו", "וכמריו", "עליו", "יגילו", "על", "כבודו", "כי", "גלה", "ממנו", "אל", "תקרי", "כבודו", "אלא", "כבידו"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution17.drop 12).take 3 = ["(ישעיהו", "מו,", "א)"]) else
  if p = «rabbi-yannai» then decide ((attribution17.drop 32).take 1 = ["ינאי"]) else
  if p = «hoshea-(the-prophet)» then decide ((attribution17.drop 35).take 1 = ["(הושע"]) else
  false

theorem mixedTargets (firstIdol : Prop) (secondIdol : Prop) : (participant «isaiah» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    ((firstIdol ∨ secondIdol) ∧ ¬pair «rav-nachman-b-yaakov» firstIdol secondIdol ↔ (firstIdol ↔ ¬secondIdol)) := by
  refine ⟨by decide, ?_⟩
  unfold pair at *
  grind

theorem orderIrrelevant (firstIdol : Prop) (secondIdol : Prop) : (participant «isaiah» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    (pair «rav-nachman-b-yaakov» firstIdol secondIdol ↔ pair «rav-nachman-b-yaakov» secondIdol firstIdol) := by
  refine ⟨by decide, ?_⟩
  unfold pair at *
  grind

end Talmud.SatireException
