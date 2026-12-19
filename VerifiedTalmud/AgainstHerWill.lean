import VerifiedTalmud.Catalog
/-! 6a:1. Asked. No. -/
namespace Talmud.AgainstHerWill
open Catalog

def words : List String := ["מי", "קא", "רמינן", "לה", "עליה", "בעל", "כרחיה"]

abbrev forced4538 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["מי", "קא", "רמינן", "לה"]) ∧
    (forced4538 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["עליה", "בעל", "כרחיה"]) ∧
    (forced4538 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgainstHerWill
