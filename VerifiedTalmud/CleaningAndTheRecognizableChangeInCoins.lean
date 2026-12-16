import VerifiedTalmud.Catalog
/-! 96b:5. Compare cleaning old coins with blackening new ones in Rav Pappa’s examples. A lasting detectable change is attributed to the latter. The answer focuses on whether prior blackening can still be recognized after cleaning. Record that fact separately from current appearance. -/
namespace Talmud.CleaningAndTheRecognizableChangeInCoins
open Catalog

def words : List String := ["שחימי", "ועבדינהו", "חדתי", "לא", "קני", "חדתי", "ועבדינהו", "שחימי", "קני", "מאי", "אמרת", "הדר", "עביד", "להו", "חדתי", "מידע", "ידיע", "שיחמייהו:"]

abbrev acquired501 (darkened detectable : Bool) := darkened && detectable

theorem textualCase  :
    ((words.drop 0).take 9 = ["שחימי", "ועבדינהו", "חדתי", "לא", "קני", "חדתי", "ועבדינהו", "שחימי", "קני"]) ∧
    (acquired501 false false = false ∧ acquired501 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 9).take 9 = ["מאי", "אמרת", "הדר", "עביד", "להו", "חדתי", "מידע", "ידיע", "שיחמייהו:"]) ∧
    (acquired501 true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CleaningAndTheRecognizableChangeInCoins
