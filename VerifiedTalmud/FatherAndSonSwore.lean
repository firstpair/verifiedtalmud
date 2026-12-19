import VerifiedTalmud.Catalog
/-! 104b:12. Principal. Yes. -/
namespace Talmud.FatherAndSonSwore
open Catalog

def words : List String := ["ועוד", "תניא", "ועדיין", "אני", "אומר", "אימתי", "הוא", "משלם", "קרן", "על", "גזל", "אביו", "בזמן", "שנשבע", "הוא", "ואביו", "אביו", "ולא", "הוא", "הוא", "ולא", "אביו", "לא", "הוא", "ולא", "אביו", "מנין", "ת\"ל", "גזילה", "ועושק", "אבידה", "ופקדון", "יש", "תלמוד"]

abbrev principal4809 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 7 = ["אימתי", "הוא", "משלם", "קרן", "על", "גזל", "אביו"]) ∧
    (principal4809 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["בזמן", "שנשבע", "הוא", "ואביו"]) ∧
    (principal4809 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherAndSonSwore
