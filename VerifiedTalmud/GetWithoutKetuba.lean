import VerifiedTalmud.Catalog
/-! 88b:12. Yes. None. -/
namespace Talmud.GetWithoutKetuba
open Catalog

def words : List String := ["מתני׳", "הוציאה", "גט", "ואין", "עמו", "כתובה"]

abbrev ketuba4204 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 2 = ["הוציאה", "גט"]) ∧
    (ketuba4204 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ואין", "עמו", "כתובה"]) ∧
    (ketuba4204 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GetWithoutKetuba
