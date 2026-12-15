import VerifiedTalmud.Catalog
/-! 7b:10. Temple denotes the defilement under discussion. Personal means currently subject to an individual offering. Consider only the exclusion introduced here. Hold the Temple context fixed and isolate the absence of an individual offering requirement. -/
namespace Talmud.TheGoatAndAnIndividualOffering
open Catalog

def words : List String := ["יכול", "על", "כל", "טומאה", "שבקודש", "יהא", "שעיר", "זה", "מכפר", "תלמוד", "לומר", "(ויקרא", "טז,", "טז)", "ומפשעיהם", "לכל", "חטאתם", "חטאים", "דומיא", "דפשעים", "מה", "פשעים", "שאינם", "בני", "קרבן", "אף", "חטאים", "שאינם", "בני", "קרבן"]

abbrev eligible (temple personal : Bool) := temple && !personal

theorem textualCase (t p : Bool) :
    ((words.drop 0).take 9 = ["יכול", "על", "כל", "טומאה", "שבקודש", "יהא", "שעיר", "זה", "מכפר"] ∧
     (words.drop 14).take 3 = ["ומפשעיהם", "לכל", "חטאתם"]) ∧
    (eligible t p ≠ t ↔ t = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 3 = ["חטאים", "דומיא", "דפשעים"] ∧
     (words.drop 20).take 10 = ["מה", "פשעים", "שאינם", "בני", "קרבן", "אף", "חטאים", "שאינם", "בני", "קרבן"]) ∧
    (eligible true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheGoatAndAnIndividualOffering
