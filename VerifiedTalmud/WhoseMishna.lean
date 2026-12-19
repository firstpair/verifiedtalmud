import VerifiedTalmud.Catalog
/-! 79a:4. Not so. Asked. -/
namespace Talmud.WhoseMishna
open Catalog

def words : List String := ["במוקדשין", "אינו", "כן", "וכו':", "מתני׳", "מני"]

abbrev asked4462 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["במוקדשין", "אינו", "כן"]) ∧
    (asked4462 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["מתני׳", "מני"]) ∧
    (asked4462 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseMishna
