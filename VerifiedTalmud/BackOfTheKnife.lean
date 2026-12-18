import VerifiedTalmud.Catalog
/-! 141b:1. The back of a knife. The back of a knife. -/
namespace Talmud.BackOfTheKnife
open Catalog

def words : List String := ["במה", "מגררו", "א\"ר", "אבהו", "בגב", "סכין"]

abbrev manner3300 : String := "back of a knife"

theorem textualCase  :
    ((words.drop 0).take 2 = ["במה", "מגררו"]) ∧
    (manner3300 = "back of a knife") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["בגב", "סכין"]) ∧
    (manner3300 = "back of a knife") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BackOfTheKnife
