import VerifiedTalmud.Catalog
/-! 76a:6. Taught. Asked. -/
namespace Talmud.WhichBride
open Catalog

def words : List String := ["ותנא", "תונא", "כלה", "הי", "כלה", "אילימא"]

abbrev asked5163 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ותנא", "תונא", "כלה"]) ∧
    (asked5163 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["הי", "כלה", "אילימא"]) ∧
    (asked5163 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichBride
