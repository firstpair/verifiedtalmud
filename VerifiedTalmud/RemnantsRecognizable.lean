import VerifiedTalmud.Catalog
/-! 33b:1. The flag says whether the remnants are recognizable. One whose remnants are not. -/
namespace Talmud.RemnantsRecognizable
open Catalog

def words : List String := ["אמר", "אמר", "קרא", "(דברים", "יח,", "ד)", "ראשית", "ששיריה", "ניכרין", "לישראל", "יצתה", "זו", "שאין", "שיריה", "ניכרין"]

abbrev teruma2768 (remnantsSeen : Bool) : Bool := remnantsSeen

theorem textualCase  :
    ((words.drop 6).take 4 = ["ראשית", "ששיריה", "ניכרין", "לישראל"]) ∧
    (teruma2768 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["יצתה", "זו", "שאין", "שיריה", "ניכרין"]) ∧
    (teruma2768 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemnantsRecognizable
