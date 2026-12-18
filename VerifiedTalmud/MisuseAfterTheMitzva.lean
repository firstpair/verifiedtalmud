import VerifiedTalmud.Catalog
/-! 6a:9. The flags say whether the item is the removed ashes and whether its mitzva is done. The removed ashes: done, yet subject to misuse. -/
namespace Talmud.MisuseAfterTheMitzva
open Catalog

def words : List String := ["אלמה", "לא", "והרי", "תרומת", "הדשן", "דנעשית", "מצותה", "ומועלין", "בה"]

abbrev misuse2467 (ashes done : Bool) : Bool := ashes || !done

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלמה", "לא"]) ∧
    (misuse2467 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["והרי", "תרומת", "הדשן", "דנעשית", "מצותה", "ומועלין", "בה"]) ∧
    (misuse2467 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MisuseAfterTheMitzva
