import VerifiedTalmud.Catalog
/-! 113a:9. The flag says whether the marriage would otherwise be avoided. A woman wants to marry more than a man does, so she will not refrain. -/
namespace Talmud.KetubahForTheDeafMansWife
open Catalog

def words : List String := ["אי", "הכי", "פקחת", "לחרש", "ליתקן", "לה", "כתובה", "דא\"כ", "מימנעי", "ולא", "מינסבי", "יותר", "משהאיש", "רוצה", "לישא", "אשה", "רוצה", "להנשא"]

abbrev enact2390 (wouldBeAvoided : Bool) : Bool := wouldBeAvoided

theorem textualCase  :
    ((words.drop 0).take 7 = ["אי", "הכי", "פקחת", "לחרש", "ליתקן", "לה", "כתובה"]) ∧
    (enact2390 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["יותר", "משהאיש", "רוצה", "לישא", "אשה", "רוצה", "להנשא"]) ∧
    (enact2390 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KetubahForTheDeafMansWife
