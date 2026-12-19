import VerifiedTalmud.Catalog
/-! 6b:1. The flag says whether the mother is clean. Clean. -/
namespace Talmud.BornOfTheCleanIsClean
open Catalog

def words : List String := ["הכי", "קאמר", "דבר", "הבא", "ממעלי", "הגרה", "וממפריסי", "הפרסה", "לא", "תיכול", "ת\"ל", "(ויקרא", "יא", "ד)", "גמל", "טמא", "הוא", "הוא", "טמא", "ואין", "טמא", "הנולד", "מן", "הטהור", "טמא", "אלא", "טהור"]

abbrev clean3497 (motherClean : Bool) : Bool := motherClean

theorem textualCase  :
    ((words.drop 17).take 7 = ["הוא", "טמא", "ואין", "טמא", "הנולד", "מן", "הטהור"]) ∧
    (clean3497 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 3 = ["טמא", "אלא", "טהור"]) ∧
    (clean3497 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BornOfTheCleanIsClean
