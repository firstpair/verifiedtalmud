import VerifiedTalmud.Catalog
/-! 80b:2. The designation covers both the offering and its loaves. The aligned explanation applies the naming argument to funds. The bare Rav Kahana is ambiguous in the catalog. The offering itself is not called bread. Bread funds do not extend to the offering, although the converse use is admitted. -/
namespace Talmud.ThanksOfferingNamesTheBreadAsWell
open Catalog

def words : List String := ["מאי", "טעמא", "אילימא", "משום", "דרב", "כהנא", "דאמר", "רב", "כהנא", "מנין", "ללחמי", "תודה", "שנקראו", "תודה", "שנאמר", "(ויקרא", "ז,", "יב)", "והקריב", "על", "זבח", "התודה", "חלות", "מצות", "אי", "הכי", "איפכא", "נמי", "לחם", "איקרי", "תודה", "תודה", "לא", "איקרי", "לחם"]

abbrev mayUse (fundForBread targetBread : Bool) := !fundForBread || targetBread

theorem textualCase (t : Bool) :
    ((words.drop 9).take 5 = ["מנין", "ללחמי", "תודה", "שנקראו", "תודה"] ∧
     (words.drop 28).take 3 = ["לחם", "איקרי", "תודה"]) ∧
    (mayUse false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 31).take 4 = ["תודה", "לא", "איקרי", "לחם"]) ∧
    (mayUse true false = false ∧ mayUse false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksOfferingNamesTheBreadAsWell
