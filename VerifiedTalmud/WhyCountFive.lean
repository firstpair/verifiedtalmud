import VerifiedTalmud.Catalog
/-! 2b:7. One offering. Why. -/
namespace Talmud.WhyCountFive
open Catalog

def words : List String := ["תו", "הא", "דתנן", "ה'", "מביאין", "קרבן", "אחד", "על", "עבירות", "הרבה", "מניינא", "למה", "לי"]

abbrev five4612 : Nat := 5

theorem textualCase  :
    ((words.drop 3).take 7 = ["ה'", "מביאין", "קרבן", "אחד", "על", "עבירות", "הרבה"]) ∧
    (five4612 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["מניינא", "למה", "לי"]) ∧
    (five4612 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyCountFive
