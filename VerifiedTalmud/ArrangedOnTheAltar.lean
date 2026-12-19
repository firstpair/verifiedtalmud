import VerifiedTalmud.Catalog
/-! 45b:1. On the altar. On the altar. -/
namespace Talmud.ArrangedOnTheAltar
open Catalog

def words : List String := ["שסודרן", "על", "גבי", "מזבח", "ואם", "אין", "מחזיקן", "שסודרן", "על", "הכבש", "או", "ע\"ג", "סובב", "עד", "שיעשה", "מערכה", "גדולה", "וסודרן", "ת\"ל", "(ויקרא", "ו,", "ג)", "אשר", "תאכל", "האש", "את", "העולה", "על", "המזבח"]

abbrev onAltar4284 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["שסודרן", "על", "גבי", "מזבח"]) ∧
    (onAltar4284 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 7 = ["אשר", "תאכל", "האש", "את", "העולה", "על", "המזבח"]) ∧
    (onAltar4284 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArrangedOnTheAltar
