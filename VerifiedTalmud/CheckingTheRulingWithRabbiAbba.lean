import VerifiedTalmud.Catalog
/-! 50a:10. Hold the intestinal perforation fixed. Under the contrasted view a mucus seal would suffice. Rabbi Abba denies endorsing that view. Use the aligned explanation of the negative reply. The father is identified within the speaker’s patronymic. -/
namespace Talmud.CheckingTheRulingWithRabbiAbba
open Catalog

def words : List String := ["אמר", "מאן", "דהוא", "איזכי", "ואיסק", "ואגמרה", "לשמעתא", "מפומיה", "דמרה", "כי", "סליק", "אשכחיה", "לרבי", "אבא", "בריה", "דר'", "חייא", "בר", "אבא", "א\"ל", "אמר", "מר", "הלכה", "כרשב\"ג", "בטרפה", "א\"ל", "הא", "אין", "הלכה", "אמרי"]

abbrev classifiedTereifa (follows sealedCase : Bool) := !(follows && sealedCase)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 12).take 3 = ["לרבי", "אבא", "בריה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 15).take 4 = ["דר'", "חייא", "בר", "אבא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 23).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 5 = ["אמר", "מר", "הלכה", "כרשב\"ג", "בטרפה"] ∧
     (words.drop 26).take 4 = ["הא", "אין", "הלכה", "אמרי"]) ∧
    (classifiedTereifa true s ≠ classifiedTereifa false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 4 = ["הא", "אין", "הלכה", "אמרי"]) ∧
    (classifiedTereifa false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CheckingTheRulingWithRabbiAbba
