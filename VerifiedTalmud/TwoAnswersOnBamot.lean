import VerifiedTalmud.Catalog
/-! 120a:10. Nonsacred vs sacred. Great vs small altar. -/
namespace Talmud.TwoAnswersOnBamot
open Catalog

def words : List String := ["מר", "משני", "כאן", "בחולין", "כאן", "בקדשים", "ומר", "משני", "כאן", "בקדשי", "במה", "גדולה", "כאן", "בקדשי", "במה", "קטנה"]

abbrev answers4149 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 6 = ["מר", "משני", "כאן", "בחולין", "כאן", "בקדשים"]) ∧
    (answers4149 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["כאן", "בקדשי", "במה", "גדולה", "כאן", "בקדשי", "במה", "קטנה"]) ∧
    (answers4149 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAnswersOnBamot
