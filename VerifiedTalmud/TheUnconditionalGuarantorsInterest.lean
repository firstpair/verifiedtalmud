import VerifiedTalmud.Catalog
/-! 47a:1. Other land is independently sufficient for collection. Choice means a benefit to the guarantor from preserving both fields. Remove only the benefit of a wider choice. The model does not decide which report governs. -/
namespace Talmud.TheUnconditionalGuarantorsInterest
open Catalog

def words : List String := ["קבלן", "אמרי", "לה", "מעיד", "ואמרי", "לה", "אינו", "מעיד", "אמרי", "לה", "מעיד", "כערב", "דמי", "ואמרי", "לה", "אינו", "מעיד", "דניחא", "ליה", "דלהוו", "בידיה", "תרוייהו", "דכי", "אתי", "בע\"ח", "מאי", "דבעי", "שקיל"]

abbrev accepts (strict otherLand choice : Bool) := otherLand && !(strict && choice)

theorem textualCase (o c : Bool) :
    ((words.drop 8).take 5 = ["אמרי", "לה", "מעיד", "כערב", "דמי"] ∧
     (words.drop 13).take 9 = ["ואמרי", "לה", "אינו", "מעיד", "דניחא", "ליה", "דלהוו", "בידיה", "תרוייהו"]) ∧
    (accepts true o c ≠ accepts false o c ↔ o = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (o : Bool) :
    ((words.drop 22).take 6 = ["דכי", "אתי", "בע\"ח", "מאי", "דבעי", "שקיל"]) ∧
    (accepts true o false = accepts false o false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheUnconditionalGuarantorsInterest
