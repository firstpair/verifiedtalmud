import VerifiedTalmud.Catalog
/-! 53a:7. Only that? By any means. -/
namespace Talmud.AnyDeathPossible
open Catalog

def words : List String := ["כדתניא", "(במדבר", "לה,", "כא)", "מות", "יומת", "המכה", "רוצח", "הוא", "אין", "לי", "אלא", "במיתה", "הכתובה", "בו", "מניין", "שאם", "אי", "אתה", "יכול", "להמיתו", "במיתה", "הכתובה", "בו", "שאתה", "ממיתו", "בכל", "מיתה", "שאתה", "יכול", "להמיתו", "תלמוד", "לומר", "מות", "יומת", "המכה", "מ\"מ"]

abbrev anyDeath3847 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 6 = ["אין", "לי", "אלא", "במיתה", "הכתובה", "בו"]) ∧
    (anyDeath3847 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["מות", "יומת", "המכה", "מ\"מ"]) ∧
    (anyDeath3847 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnyDeathPossible
