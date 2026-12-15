import VerifiedTalmud.Catalog
/-! 148b:3. True marks withholding rebuke in the circumstances discussed. The example is classified as Torah law yet has that outcome. Assume the unwitting conduct and expected nonresponse of the aligned commentary throughout. The rejected restriction would exclude the Torah case. -/
namespace Talmud.TheExtensionOfTheFastAsCounterexample
open Catalog

def words : List String := ["סבור", "מינה", "הנ\"מ", "בדרבנן", "אבל", "בדאורייתא", "לא", "ולא", "היא", "ל\"ש", "בדרבנן", "ול\"ש", "בדאורייתא", "דהא", "תוספת", "דיוה\"כ", "דאורייתא", "היא", "וקא", "חזינן", "להו", "דקאכלי", "ושתו", "עד", "שתחשך", "ולא", "אמרי'", "להו", "ולא", "מידי:"]

abbrev proposed (torah : Bool) := !torah
abbrev reply (_torah : Bool) := true

theorem textualCase  :
    ((words.drop 13).take 5 = ["דהא", "תוספת", "דיוה\"כ", "דאורייתא", "היא"] ∧
     (words.drop 25).take 5 = ["ולא", "אמרי'", "להו", "ולא", "מידי:"]) ∧
    (proposed true = false ∧ reply true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 9).take 4 = ["ל\"ש", "בדרבנן", "ול\"ש", "בדאורייתא"]) ∧
    ((proposed t ≠ reply t) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheExtensionOfTheFastAsCounterexample
