import VerifiedTalmud.Catalog
/-! 63a:1. Use one for permission and zero for prohibition within this pair. The smaller bird enjoys the permission denied to the larger at the end of 62b. This mnemonic is local to the pair. -/
namespace Talmud.LittleWinePourerMnemonic
open Catalog

def words : List String := ["בת", "מזגא", "חמרא", "שריא", "וסימניך", "יפה", "כח", "הבן", "מכח", "האב"]

abbrev permission584 (small : Bool) := if small then 1 else 0

theorem textualCase  :
    ((words.drop 0).take 4 = ["בת", "מזגא", "חמרא", "שריא"]) ∧
    (permission584 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["יפה", "כח", "הבן", "מכח", "האב"]) ∧
    (permission584 false < permission584 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LittleWinePourerMnemonic
