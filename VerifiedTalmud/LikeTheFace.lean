import VerifiedTalmud.Catalog
/-! 5a:13. Asked. The face. -/
namespace Talmud.LikeTheFace
open Catalog

def words : List String := ["ואימא", "כאפי"]

abbrev asked4234 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואימא"]) ∧
    (asked4234 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["כאפי"]) ∧
    (asked4234 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeTheFace
