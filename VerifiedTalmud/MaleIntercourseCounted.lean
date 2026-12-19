import VerifiedTalmud.Catalog
/-! 3a:10. Counted. Asked. -/
namespace Talmud.MaleIntercourseCounted
open Catalog

def words : List String := ["הבא", "על", "הזכור:", "תנא", "במאי", "קא", "חשיב"]

abbrev asked5157 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הבא", "על", "הזכור:"]) ∧
    (asked5157 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["תנא", "במאי", "קא", "חשיב"]) ∧
    (asked5157 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaleIntercourseCounted
