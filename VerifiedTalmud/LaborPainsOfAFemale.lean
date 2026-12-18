import VerifiedTalmud.Catalog
/-! 31a:6. The flag says whether the child is female. She turns her face, as in intercourse; he does not. -/
namespace Talmud.LaborPainsOfAFemale
open Catalog

def words : List String := ["מאי", "שנא", "חבלי", "נקבה", "מרובין", "משל", "זכר", "זה", "בא", "כדרך", "תשמישו", "וזה", "בא", "כדרך", "תשמישו", "זו", "הופכת", "פניה", "וזה", "אין", "הופך", "פניו"]

abbrev turns2546 (female : Bool) : Bool := female

theorem textualCase  :
    ((words.drop 0).take 7 = ["מאי", "שנא", "חבלי", "נקבה", "מרובין", "משל", "זכר"]) ∧
    (turns2546 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["זו", "הופכת", "פניה", "וזה", "אין", "הופך", "פניו"]) ∧
    (turns2546 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaborPainsOfAFemale
