import VerifiedTalmud.Catalog
/-! 11a:4. Asked. First clause. -/
namespace Talmud.OnTheFirstClause
open Catalog

def words : List String := ["מאי", "לאו", "אסיפא", "לא", "ארישא"]

abbrev first4699 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מאי", "לאו", "אסיפא"]) ∧
    (first4699 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["לא", "ארישא"]) ∧
    (first4699 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnTheFirstClause
