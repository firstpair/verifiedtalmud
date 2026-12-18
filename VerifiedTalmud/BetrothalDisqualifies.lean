import VerifiedTalmud.Catalog
/-! 67b:15. The flag says whether a priest’s daughter is betrothed to an Israelite. He disqualifies her. -/
namespace Talmud.BetrothalDisqualifies
open Catalog

def words : List String := ["והאירוסין:", "אי", "בת", "כהן", "לישראל", "היא", "פסיל", "לה"]

abbrev disqualifies3462 (priestsDaughterToIsraelite : Bool) : Bool := priestsDaughterToIsraelite

theorem textualCase  :
    ((words.drop 0).take 1 = ["והאירוסין:"]) ∧
    (disqualifies3462 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 7 = ["אי", "בת", "כהן", "לישראל", "היא", "פסיל", "לה"]) ∧
    (disqualifies3462 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalDisqualifies
