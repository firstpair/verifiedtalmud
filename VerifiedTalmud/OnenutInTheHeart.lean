import VerifiedTalmud.Catalog
/-! 46b:1. Not observed. In the heart. -/
namespace Talmud.OnenutInTheHeart
open Catalog

def words : List String := ["ולא", "היו", "מתאבלין", "אבל", "אוננין", "שאין", "אנינות", "אלא", "בלב:"]

abbrev mourn3689 (inHeart : Bool) : Bool := inHeart

theorem textualCase  :
    ((words.drop 0).take 3 = ["ולא", "היו", "מתאבלין"]) ∧
    (mourn3689 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["אבל", "אוננין", "שאין", "אנינות", "אלא", "בלב:"]) ∧
    (mourn3689 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnenutInTheHeart
