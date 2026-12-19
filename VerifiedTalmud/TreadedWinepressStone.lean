import VerifiedTalmud.Catalog
/-! 74b:6. Wipe. The flag says whether he trod. -/
namespace Talmud.TreadedWinepressStone
open Catalog

def words : List String := ["והתנן", "גת", "של", "אבן", "שזפתה", "עובד", "כוכבים", "מנגבה", "והיא", "טהורה", "מתניתין", "דלא", "דרך", "בה", "ברייתא", "דדרך", "בה"]

abbrev pure5396 (trod : Bool) : Bool := !trod

theorem textualCase  :
    ((words.drop 1).take 9 = ["גת", "של", "אבן", "שזפתה", "עובד", "כוכבים", "מנגבה", "והיא", "טהורה"]) ∧
    (pure5396 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["ברייתא", "דדרך", "בה"]) ∧
    (pure5396 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreadedWinepressStone
