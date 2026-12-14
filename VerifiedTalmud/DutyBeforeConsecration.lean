import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139a:4–5. A true flag means he took the young and put them back before the mother returned. The animal was slaughtered; the second flag is whether it was consecrated before the slaughter. -/
namespace Talmud.DutyBeforeConsecration
open Catalog

def paragraph4 : List String := ["אלא", "דאגבהינהו", "לאפרוחים", "ואקדשינהו", "והדר", "הדרינהו", "האי", "אפילו", "בחולין", "נמי", "לא", "מיחייב", "דתנא", "נטל", "את", "הבנים", "והחזירן", "לקן", "ואח\"כ", "חזרה", "האם", "עליהן", "פטור", "מלשלח"]
def paragraph5 : List String := ["אלא", "דאגבהה", "לאם", "ואקדשה", "והדרה", "מעיקרא", "איחייב", "ליה", "בשילוח", "מקמי", "דאקדשה", "דתניא", "ר'", "יוחנן", "בן", "יוסף", "אומר", "הקדיש", "חיה", "ואח\"כ", "שחטה", "פטור", "מלכסות", "שחטה", "ואח\"כ", "הקדישה", "חייב", "לכסות", "שכבר", "נתחייב", "בכסוי", "קודם", "שיבא", "לידי", "הקדש"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustSend (returnedToNestFirst : Bool) := !returnedToNestFirst
abbrev mustCover (slaughtered consecratedFirst : Bool) := slaughtered && !consecratedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-yosef» then decide ((words.drop 37).take 3 = ["יוחנן", "בן", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yohanan-b-yosef» = true ∧
     (words.drop 13).take 5 = ["נטל", "את", "הבנים", "והחזירן", "לקן"]) ∧
    (mustSend r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yohanan-b-yosef» = true ∧
     (words.drop 52).take 7 = ["שכבר", "נתחייב", "בכסוי", "קודם", "שיבא", "לידי", "הקדש"]) ∧
    (mustCover true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DutyBeforeConsecration
