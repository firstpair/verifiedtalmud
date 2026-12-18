import VerifiedTalmud.Catalog
/-! 106a:1. The flag says whether a member died. The whole group. -/
namespace Talmud.OneBrotherDies
open Catalog

def words : List String := ["ידאגו", "כל", "האחין", "כולן", "אחד", "מבני", "חבורה", "שמת", "תדאג", "כל", "החבורה", "כולה", "אמרי", "לה", "דמת", "גדול", "ואמרי", "לה", "דמת", "קטן:"]

abbrev worry3370 (memberDied : Bool) : Bool := memberDied

theorem textualCase  :
    ((words.drop 0).take 4 = ["ידאגו", "כל", "האחין", "כולן"]) ∧
    (worry3370 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["אחד", "מבני", "חבורה", "שמת", "תדאג", "כל", "החבורה", "כולה"]) ∧
    (worry3370 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneBrotherDies
