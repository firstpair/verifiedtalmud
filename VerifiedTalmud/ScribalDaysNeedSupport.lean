import VerifiedTalmud.Catalog
/-! 17b:12–13. A true flag marks days instituted by the scribes, such as those in the Scroll of Fasts. Assume the festival ends on the twenty-first of the month and count both ends. That date comes from outside the paragraph. -/
namespace Talmud.ScribalDaysNeedSupport
open Catalog

def paragraph12 : List String := ["דתניא", "הימים", "האלה", "הכתובין", "במגילת", "תענית", "לפניהם", "ולאחריהם", "אסורין", "שבתות", "וימים", "טובים", "הן", "אסורין", "לפניהן", "ולאחריהן", "מותרין", "ומה", "הפרש", "בין", "זה", "לזה", "הללו", "דברי", "תורה", "ודברי", "תורה", "אין", "צריכין", "חיזוק", "הללו", "דברי", "סופרים", "ודברי", "סופרים", "צריכין", "חיזוק"]
def paragraph13 : List String := ["אמר", "מר", "מתמניא", "ביה", "עד", "סוף", "מועדא", "איתותב", "חגא", "דשבועיא", "דלא", "למיספד", "למה", "לי", "עד", "סוף", "מועד", "לימא", "עד", "המועד", "ומועד", "גופיה", "יום", "טוב", "הוא", "ואסור", "אמר", "רב", "פפא", "כדאמר", "רב", "לא", "נצרכא"]

def words : List String := paragraph12 ++ paragraph13
abbrev adjacentBarred (scribal : Bool) := scribal

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 65).take 1 = ["פפא"]) else
  if p = «rav» then decide ((words.drop 66).take 2 = ["כדאמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["ודברי", "תורה", "אין", "צריכין", "חיזוק"] ∧
     (words.drop 33).take 4 = ["ודברי", "סופרים", "צריכין", "חיזוק"]) ∧
    (adjacentBarred s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 5 = ["מתמניא", "ביה", "עד", "סוף", "מועדא"]) ∧
    (a = 8 → b = 21 → b - a + 1 = 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ScribalDaysNeedSupport
