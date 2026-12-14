import VerifiedTalmud.Catalog
/-! 57a:12–13. A true flag marks the return of a lost object. A paid guardian is liable for theft and owes the principal, so his claim of theft exempts him from nothing. Abaye raises this against Rav Yosef. It is an objection and not the conclusion. -/
namespace Talmud.FinderOfLostObjectAsGuardian
open Catalog

def paragraph12 : List String := ["דא\"ר", "אלעזר", "הכל", "צריכין", "דעת", "בעלים", "חוץ", "מהשבת", "אבידה", "שהרי", "ריבתה", "בו", "תורה", "השבות", "הרבה"]
def paragraph13 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "ואת", "לא", "תסברא", "דשומר", "אבידה", "כשומר", "חנם", "דמי", "והא", "אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "הטוען", "טענת", "גנב", "באבידה", "משלם", "תשלומי", "כפל", "ואי", "ס\"ד", "שומר", "שכר", "הוי", "אמאי", "משלם", "תשלומי", "כפל", "קרנא", "בעי", "שלומי"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsOwnerKnowledge (lostObject : Bool) := !lostObject
abbrev paysDouble (paidGuardian claimsTheft : Bool) := claimsTheft && !paidGuardian

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 30).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["הכל", "צריכין", "דעת", "בעלים", "חוץ", "מהשבת", "אבידה"]) ∧
    (needsOwnerKnowledge l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 7 = ["הטוען", "טענת", "גנב", "באבידה", "משלם", "תשלומי", "כפל"] ∧
     (words.drop 52).take 3 = ["קרנא", "בעי", "שלומי"]) ∧
    (paysDouble p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FinderOfLostObjectAsGuardian
