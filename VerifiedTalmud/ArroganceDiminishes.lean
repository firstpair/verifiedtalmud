import VerifiedTalmud.Catalog
/-! 5a:21. The flag says whether the person is arrogant. He is ultimately diminished. -/
namespace Talmud.ArroganceDiminishes
open Catalog

def words : List String := ["א\"ר", "אשי", "כל", "אדם", "שיש", "בו", "גסות", "הרוח", "לסוף", "נפחת", "שנאמר"]

abbrev diminished2577 (arrogant : Bool) : Bool := arrogant

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["א\"ר", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 6 = ["כל", "אדם", "שיש", "בו", "גסות", "הרוח"]) ∧
    (diminished2577 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 2 = ["לסוף", "נפחת"]) ∧
    (diminished2577 true = true ∧ diminished2577 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArroganceDiminishes
