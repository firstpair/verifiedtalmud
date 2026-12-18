import VerifiedTalmud.Catalog
/-! 48a:13. The flag says whether the heirs are the second wife’s. The second and her heirs. -/
namespace Talmud.SecondWifesHeirsFirst
open Catalog

def words : List String := ["תא", "שמע", "נשא", "ראשונה", "ומתה", "נשא", "שניה", "ומת", "הוא", "שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה", "ה\"נ", "שנשבעה", "ומתה"]

abbrev first2784 (second : Bool) : Bool := second

theorem textualCase  :
    ((words.drop 0).take 9 = ["תא", "שמע", "נשא", "ראשונה", "ומתה", "נשא", "שניה", "ומת", "הוא"]) ∧
    (first2784 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה"]) ∧
    (first2784 true = true ∧ first2784 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondWifesHeirsFirst
