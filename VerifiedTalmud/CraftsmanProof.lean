import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CraftsmanProof
open Catalog
set_option autoImplicit false

def visible (p : Person) (b c : Prop) := p=«rav-zera» ∧ (b ∨ c)

def attribution8 : List String := ["ולטעמיך", "הא", "דאמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "כל", "מי", "שאין", "לו", "אלא", "חלוק", "אחד", "מותר", "לכבסו", "בחולו", "של", "מועד", "התם", "נמי", "יאמרו", "כל", "הסריקין", "אסורין", "סריקי", "בייתוס", "מותרין"]
def attribution9 : List String := ["הא", "אתמר", "עלה", "אמר", "מר", "בר", "רב", "אשי", "איזורו", "מוכיח", "עליו"]
def attribution10 : List String := ["רב", "אשי", "מתני", "בעי", "ר'", "זירא", "אומן", "שאבדה", "לו", "אבידה", "ערב", "הרגל", "מהו", "כיון", "דאומן", "הוא", "מוכחא", "מילתא", "או", "דלמא", "כיון", "דלא", "מוכחא", "מילתא", "כי", "הנך", "לא", "תיקו:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution8.drop 3).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «boetius-b-zenon» then decide ((attribution8.drop 26).take 2 = ["סריקי", "בייתוס"]) else
  if p = «mar-b-rav-ashi» then decide ((attribution9.drop 4).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rav-ashi» then decide ((attribution10.drop 0).take 3 = ["רב", "אשי", "מתני"]) else
  false

theorem case (b c : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «boetius-b-zenon» = true ∧
     participant «mar-b-rav-ashi» = true ∧
     participant «rav-ashi» = true) ∧
    ((visible «rav-zera» b c ∧ ¬visible «rav-zera» b False) ↔ c ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold visible at *
  grind

theorem unsettled (b : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «boetius-b-zenon» = true ∧
     participant «mar-b-rav-ashi» = true ∧
     participant «rav-ashi» = true) ∧
    (((visible «rav-zera» b True ↔ visible «rav-zera» b False) ↔ b)) := by
  refine ⟨by decide, ?_⟩
  unfold visible at *
  grind

end Talmud.CraftsmanProof
