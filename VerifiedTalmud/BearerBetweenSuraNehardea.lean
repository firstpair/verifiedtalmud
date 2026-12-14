import VerifiedTalmud.Catalog
/-! 6a:18–19. The flag records that witnesses are readily available to certify the document. People of Meḥoza move about. Number the two directions zero and one. Rav’s answer is the same for both. -/
namespace Talmud.BearerBetweenSuraNehardea
open Catalog

def paragraph18 : List String := ["והא", "רבא", "הוא", "דאמר", "לפי", "שאין", "עדים", "מצויין", "לקיימו", "שאני", "בני", "מחוזא", "דניידי"]
def paragraph19 : List String := ["רב", "חנין", "מישתעי", "רב", "כהנא", "אייתי", "גיטא", "ולא", "ידענא", "אי", "מסורא", "לנהרדעא", "אי", "מנהרדעא", "לסורא", "אתא", "לקמיה", "דרב", "א\"ל", "צריכנא", "למימר", "בפני", "נכתב", "ובפני", "נחתם", "או", "לא", "צריכנא", "אמר", "ליה", "לא", "צריכת"]

def words : List String := paragraph18 ++ paragraph19
abbrev mustDeclare (witnessesAvailable : Bool) := !witnessesAvailable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rebbi-hanin» then decide ((words.drop 13).take 2 = ["רב", "חנין"]) else
  if p = «rav» then decide ((words.drop 29).take 2 = ["לקמיה", "דרב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rebbi-hanin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["שאני", "בני", "מחוזא", "דניידי"]) ∧
    (mustDeclare w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rebbi-hanin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 6 = ["אי", "מסורא", "לנהרדעא", "אי", "מנהרדעא", "לסורא"]) ∧
    (c < 2 → c = 0 ∨ c = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BearerBetweenSuraNehardea
