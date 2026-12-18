import VerifiedTalmud.Catalog
/-! 68b:8. The flag says whether the wording is extra. Two lessons. -/
namespace Talmud.IfAManHasASon
open Catalog

def words : List String := ["ואימא", "כוליה", "להכי", "הוא", "דאתא", "אם", "כן", "נימא", "קרא", "בן", "איש", "מאי", "לאיש", "בן", "שמע", "מינה", "תרתי"]

abbrev lessons2867 (extraWord : Bool) : Nat := if extraWord then 2 else 1

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואימא", "כוליה", "להכי", "הוא", "דאתא"]) ∧
    (lessons2867 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["מאי", "לאיש", "בן", "שמע", "מינה", "תרתי"]) ∧
    (lessons2867 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfAManHasASon
