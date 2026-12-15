import VerifiedTalmud.Catalog
/-! 27b:7–8. Restrict to a placement reversal and vary whether the defect arose within sacred service. The predicate records inclusion by the stated ground. Yehuda raises no disagreement in either direction. The following question proposes that the altar has already received the blood. -/
namespace Talmud.TheAltarAndReversedPositions
open Catalog

def paragraph7 : List String := ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו", "מרבה", "אני", "את", "אלו", "שהיה", "פסולן", "בקודש", "ומוציא", "אני", "את", "אלו", "שלא", "היה", "פסולן", "בקודש"]
def paragraph8 : List String := ["קתני", "מיהא", "הניתנין", "למטה", "שנתנן", "למעלה", "ולמעלה", "שנתנן", "למטה", "ולא", "פליג", "רבי", "יהודה", "מ\"ט", "לאו", "משום", "דקלטיה", "מזבח", "ושמע", "מינה", "לא", "יאספנו"]

def words : List String := paragraph7 ++ paragraph8
abbrev reversedPosition (expectedHigh actualHigh : Bool) := decide (expectedHigh ≠ actualHigh)
abbrev retained (inService expectedHigh actualHigh : Bool) := inService && reversedPosition expectedHigh actualHigh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 15 = ["מרבה", "אני", "את", "אלו", "שהיה", "פסולן", "בקודש", "ומוציא", "אני", "את", "אלו", "שלא", "היה", "פסולן", "בקודש"]) ∧
    (retained s true false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 11 = ["הניתנין", "למטה", "שנתנן", "למעלה", "ולמעלה", "שנתנן", "למטה", "ולא", "פליג", "רבי", "יהודה"]) ∧
    (retained true h (!h) = true ∧ retained true (!h) h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheAltarAndReversedPositions
