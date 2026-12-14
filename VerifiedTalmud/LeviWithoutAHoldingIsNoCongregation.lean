import VerifiedTalmud.Catalog
/-! 6b:2. The first flag marks a tribe with a holding in the land, the second the tribe of Levi. Levi, which has no holding, is not called a congregation whatever the first flag. The speaker, רב אחא ברבי יעקב, may be Rav Aḥa bar Yaakov, but the form “son of Rabbi Yaakov” does not settle it, so he is not linked. The first flag marks a holding in the land, read from the verse “I will give this land to your seed”, the second the tribe of Levi. Every tribe with a holding is a congregation. -/
namespace Talmud.LeviWithoutAHoldingIsNoCongregation
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אחא", "ברבי", "יעקב", "שבטו", "של", "לוי", "לא", "איקרו", "קהל", "דכתיב", "(בראשית", "מח,", "ד)", "הנני", "מפרך", "והרביתך", "ונתתיך", "לקהל", "עמים", "וגו'", "כל", "שיש", "לו", "אחוזה", "איקרי", "קהל", "וכל", "שאין", "לו", "אחוזה", "לא", "איקרי", "קהל"]

abbrev calledKahal (hasHolding isLevi : Bool) := hasHolding && !isLevi

theorem textualCase (h : Bool) :
    ((words.drop 6).take 6 = ["שבטו", "של", "לוי", "לא", "איקרו", "קהל"]) ∧
    (calledKahal h true = false ∧ calledKahal false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l : Bool) :
    ((words.drop 23).take 6 = ["כל", "שיש", "לו", "אחוזה", "איקרי", "קהל"]) ∧
    (calledKahal true false = true ∧ calledKahal false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LeviWithoutAHoldingIsNoCongregation
