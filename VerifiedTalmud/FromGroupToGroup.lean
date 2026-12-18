import VerifiedTalmud.Catalog
/-! 85b:1. The flag says whether taken outside its group. “Outside” its eating place. -/
namespace Talmud.FromGroupToGroup
open Catalog

def words : List String := ["מחבורה", "לחבורה", "מנין", "דתניא", "(שמות", "יב,", "מו)", "לא", "תוציא", "מן", "הבית", "מן", "הבשר", "חוצה", "אין", "לי", "אלא", "מבית", "לבית", "מחבורה", "לחבורה", "מנין", "ת\"ל", "חוצה", "חוץ", "לאכילתו"]

abbrev violates3256 (outsideGroup : Bool) : Bool := outsideGroup

theorem textualCase  :
    ((words.drop 0).take 3 = ["מחבורה", "לחבורה", "מנין"]) ∧
    (violates3256 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["ת\"ל", "חוצה", "חוץ", "לאכילתו"]) ∧
    (violates3256 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromGroupToGroup
