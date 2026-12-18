import VerifiedTalmud.Catalog
/-! 29b:14. Consider the borrower’s purpose and hold all independent handling conditions fixed. Ordinary reading excludes first study in this classification. Compare an unrestricted reading permission with the express restriction against learning a passage for the first time in the borrowed scroll. -/
namespace Talmud.ReadingAndFirstStudyInABorrowedScroll
open Catalog

def words : List String := ["פותחו", "וקורא", "בו", "פשיטא", "ואלא", "למאי", "שייליה", "מיניה", "סיפא", "איצטריכא", "ליה", "ובלבד", "שלא", "ילמוד", "בו", "בתחלה"]

abbrev use1554 (reading firstStudy : Bool) := reading && !firstStudy

theorem textualCase (r : Bool) :
    ((words.drop 0).take 8 = ["פותחו", "וקורא", "בו", "פשיטא", "ואלא", "למאי", "שייליה", "מיניה"]) ∧
    (use1554 r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r f : Bool) :
    ((words.drop 8).take 8 = ["סיפא", "איצטריכא", "ליה", "ובלבד", "שלא", "ילמוד", "בו", "בתחלה"]) ∧
    (use1554 r f ≠ r ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.ReadingAndFirstStudyInABorrowedScroll
