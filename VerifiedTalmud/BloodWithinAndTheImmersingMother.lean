import VerifiedTalmud.Catalog
/-! 42a:15–17. Categories: 0 menstruating woman, 1 zava, 2 one who watches a day for a day, 3 a woman after childbirth, 4 any other discharge. The second flag marks blood that has left the body. Days count from the birth; the seven days of impurity for a male child come from Leviticus 12, not from the passage. The case is one whose impure days have ended and who went to immerse. -/
namespace Talmud.BloodWithinAndTheImmersingMother
open Catalog

def paragraph15 : List String := ["ת\"ר", "הנדה", "והזבה", "והשומרת", "יום", "כנגד", "יום", "והיולדת", "כולן", "מטמאות", "בפנים", "כבחוץ"]
def paragraph16 : List String := ["בשלמא", "כולהו", "לחיי", "אלא", "יולדת", "אי", "בימי", "נדה", "נדה", "אי", "בימי", "זיבה", "זיבה"]
def paragraph17 : List String := ["לא", "צריכא", "שירדה", "לטבול", "מטומאה", "לטהרה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev impureWithin (category : Nat) (leftBody : Bool) : Bool := decide (category ≤ 3) || leftBody
abbrev mattersForMother (daysPassed : Nat) (goingToImmerse : Bool) : Bool := decide (daysPassed ≥ 7) && goingToImmerse

theorem textualCase  :
    ((words.drop 8).take 4 = ["כולן", "מטמאות", "בפנים", "כבחוץ"]) ∧
    (impureWithin 3 false = true ∧ impureWithin 0 false = true ∧ impureWithin 4 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["לא", "צריכא", "שירדה", "לטבול", "מטומאה", "לטהרה"]) ∧
    (mattersForMother 7 true = true ∧ mattersForMother 6 true = false ∧ mattersForMother 7 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodWithinAndTheImmersingMother
