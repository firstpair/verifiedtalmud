import VerifiedTalmud.Catalog
/-! 115a:18–19. In Rav Huna’s proposed reply, exactly one of the two designated animals effects atonement. Mark the other as a burnt offering from the outset. This is a possible reconciliation. Which animal will effect atonement is a parameter. -/
namespace Talmud.TwoGuiltOfferingsAsSecurity
open Catalog

def paragraph18 : List String := ["לימא", "תיהוי", "תיובתיה", "דרב", "הונא"]
def paragraph19 : List String := ["אמר", "לך", "רב", "הונא", "הכא", "במאי", "עסקינן", "כגון", "שהפריש", "שתי", "אשמות", "לאחריות", "דחד", "מינייהו", "מעיקרא", "עולה", "היא"]

def words : List String := paragraph18 ++ paragraph19
abbrev burntFromOutset (firstUsed : Bool) := (!firstUsed,firstUsed)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["לימא", "תיהוי", "תיובתיה", "דרב", "הונא"] ∧
     (words.drop 13).take 9 = ["שהפריש", "שתי", "אשמות", "לאחריות", "דחד", "מינייהו", "מעיקרא", "עולה", "היא"]) ∧
    ((burntFromOutset f).1 ≠ (burntFromOutset f).2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 4 = ["אמר", "לך", "רב", "הונא"] ∧
     (words.drop 17).take 5 = ["דחד", "מינייהו", "מעיקרא", "עולה", "היא"]) ∧
    ((burntFromOutset f).1 = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoGuiltOfferingsAsSecurity
