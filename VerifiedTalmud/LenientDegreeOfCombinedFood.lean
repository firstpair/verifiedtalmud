import VerifiedTalmud.Catalog
/-! 31a:7–8. Food of first and of second degree join to the measure and impart impurity as the more lenient, second degree. The definition returns the higher degree number. Rav Hamnuna is left unnamed: the catalog splits him into two entries and the passage does not say which. Perhaps the mishna speaks of food whose measure was not completed again, so it proves nothing about a measure restored. The flags mark a case without refilling and the joining of the food. -/
namespace Talmud.LenientDegreeOfCombinedFood
open Catalog

def paragraph7 : List String := ["אמר", "רב", "המנונא", "מנא", "אמינא", "לה", "דתנן", "האוכל", "שנטמא", "באב", "הטומאה", "ושנטמא", "בולד", "הטומאה", "מצטרפין", "זה", "עם", "זה", "לטמא", "בקל", "שבשניהם", "מאי", "לאו", "אע\"ג", "דהדר", "מלייה"]
def paragraph8 : List String := ["דלמא", "דלא", "הדר", "מלייה"]

def words : List String := paragraph7 ++ paragraph8
abbrev combined (d1 d2 : Nat) : Nat := if d1 < d2 then d2 else d1
abbrev proves (notRefilled combines : Bool) := !notRefilled && combines

theorem textualCase (a b : Nat) :
    ((words.drop 18).take 3 = ["לטמא", "בקל", "שבשניהם"]) ∧
    (combined 1 2 = 2 ∧ a ≤ combined a b ∧ b ≤ combined a b) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_, ?_⟩ <;> unfold combined <;> split <;> omega

theorem consequence (c : Bool) :
    ((words.drop 26).take 4 = ["דלמא", "דלא", "הדר", "מלייה"]) ∧
    (proves true c = false ∧ proves false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LenientDegreeOfCombinedFood
