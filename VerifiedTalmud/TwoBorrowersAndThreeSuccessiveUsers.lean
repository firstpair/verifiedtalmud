import VerifiedTalmud.Catalog
/-! 59b:19–20. Either specified borrower category suffices in this lending case. The flags describe the borrower. The three successive users share one garment or one bench. The final plural ruling covers all three when there is no distinguishing attribution. -/
namespace Talmud.TwoBorrowersAndThreeSuccessiveUsers
open Catalog

def paragraph19 : List String := ["מתני׳", "השאילה", "חלוקה", "לנכרית", "או", "לנדה", "הרי", "זו", "תולה", "בה"]
def paragraph20 : List String := ["ג'", "נשים", "שלבשו", "חלוק", "אחד", "או", "שישבו", "על", "ספסל", "אחד", "ונמצא", "עליו", "דם", "כולן", "טמאות"]

def words : List String := paragraph19 ++ paragraph20
abbrev attributed123 (gentile menstruating : Bool) := gentile || menstruating

theorem textualCase (g m : Bool) :
    ((words.drop 1).take 9 = ["השאילה", "חלוקה", "לנכרית", "או", "לנדה", "הרי", "זו", "תולה", "בה"]) ∧
    (attributed123 g m = true ↔ g = true ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence  :
    ((words.drop 10).take 10 = ["ג'", "נשים", "שלבשו", "חלוק", "אחד", "או", "שישבו", "על", "ספסל", "אחד"] ∧
     (words.drop 23).take 2 = ["כולן", "טמאות"]) ∧
    (paragraph20[4]? = paragraph20[9]? ∧ paragraph20[3]? ≠ paragraph20[8]? ∧ paragraph20.drop 13 = ["כולן","טמאות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBorrowersAndThreeSuccessiveUsers
