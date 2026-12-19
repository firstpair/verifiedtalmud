import VerifiedTalmud.Catalog
/-! 15a:24. Creditor. Improvement. -/
namespace Talmud.CreditorImprovement
open Catalog

def words : List String := ["איבעית", "אימא", "בבעל", "חוב", "ולא", "קשיא", "כאן", "בשבח"]

abbrev improvement5143 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["איבעית", "אימא", "בבעל", "חוב"]) ∧
    (improvement5143 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ולא", "קשיא", "כאן", "בשבח"]) ∧
    (improvement5143 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreditorImprovement
