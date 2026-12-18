import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MealEvidence
open Catalog
set_option autoImplicit false

def evidence (p : Person) (e s : Prop) := p=«rav» ∧ (e ∧ s)

def attribution4 : List String := ["אמר", "רב", "יוסף", "לא", "שמיע", "לי", "הא", "שמעתא", "אמר", "ליה", "אביי", "את", "אמרת", "ניהלן", "ואהא", "אמרת", "ניהלן", "האחין", "שהיו", "אוכלין", "על", "שלחן", "אביהן", "וישנים", "בבתיהן", "צריכין", "עירוב", "לכל", "אחד", "ואחד", "ואמרינן", "לך", "שמע", "מינה", "מקום", "לינה", "גורם", "ואמרת", "לן", "עלה", "אמר", "רב", "יהודה", "אמר", "רב", "במקבלי", "פרס", "שנו"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution4.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((attribution4.drop 10).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 41).take 2 = ["רב", "יהודה"]) else
  false

theorem insufficient (e s : Prop) (h : evidence «rav» e s) (l : Prop) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «abaye» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (((l ∧ s) ∨ (¬l ∧ e)) ↔ ((¬l ∧ s) ∨ (l ∧ e))) := by
  refine ⟨by decide, ?_⟩
  unfold evidence at *
  grind

theorem contrast (e s : Prop) (k : s) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «abaye» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬evidence «rav» e s ↔ ¬e) := by
  refine ⟨by decide, ?_⟩
  unfold evidence at *
  grind

end Talmud.MealEvidence
