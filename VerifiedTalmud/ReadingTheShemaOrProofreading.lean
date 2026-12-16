import VerifiedTalmud.Catalog
/-! 13a:22–24. The first test asks only for intentional recitation. The proposed general inference adds specific intent to fulfill the mitzva. A person merely checking the text can fail even the first test. That case cannot decide which of the two standards governs. -/
namespace Talmud.ReadingTheShemaOrProofreading
open Catalog

def paragraph22 : List String := ["גמ׳", "ש\"מ", "מצות", "צריכות", "כוונה"]
def paragraph23 : List String := ["מאי", "אם", "כוון", "לבו", "לקרות", "לקרות", "והא", "קא", "קרי"]
def paragraph24 : List String := ["בקורא", "להגיה:"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev readings323 (recite fulfill : Bool) := (recite, recite && fulfill)

theorem textualCase (r f : Bool) :
    ((words.drop 1).take 4 = ["ש\"מ", "מצות", "צריכות", "כוונה"] ∧
     (words.drop 5).take 5 = ["מאי", "אם", "כוון", "לבו", "לקרות"]) ∧
    (readings323 r f = (true,false) ↔ r = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 10).take 4 = ["לקרות", "והא", "קא", "קרי"] ∧
     (words.drop 14).take 2 = ["בקורא", "להגיה:"]) ∧
    (readings323 false f = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ReadingTheShemaOrProofreading
