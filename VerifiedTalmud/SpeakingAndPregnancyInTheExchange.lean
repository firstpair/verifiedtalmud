import VerifiedTalmud.Catalog
/-! 13b:9–10. Compare certainty of intercourse in pregnancy with mere seclusion in the speaking case. Leave the credibility ruling separate. Rav Asi, whose numbered identity remains open, takes speaking to entail intercourse. Assume the contrast requires different degrees of certainty as in the aligned explanation. -/
namespace Talmud.SpeakingAndPregnancyInTheExchange
open Catalog

def paragraph9 : List String := ["מאי", "קאמר", "להו", "ומאי", "קמהדרי", "ליה", "הכי", "קאמרי", "ליה", "השבתנו", "על", "המעוברת", "מה", "תשיבנו", "על", "המדברת", "אמר", "להם", "מדברת", "היינו", "שבויה", "אמרו", "לו", "שאני", "שבויה", "דרוב", "עובדי", "כוכבים", "פרוצים", "בעריות", "הם", "אמר", "להם", "הא", "נמי", "כיון", "דאיסתתר", "אין", "אפוטרופוס", "לעריות"]
def paragraph10 : List String := ["קתני", "מיהת", "תרתי", "מדברת", "ומעוברת", "תיובתא", "דרב", "אסי", "תיובתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev certain (asi pregnant : Bool) := pregnant || asi

theorem textualCase  :
    ((words.drop 9).take 7 = ["השבתנו", "על", "המעוברת", "מה", "תשיבנו", "על", "המדברת"]) ∧
    (certain false true ≠ certain false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 40).take 9 = ["קתני", "מיהת", "תרתי", "מדברת", "ומעוברת", "תיובתא", "דרב", "אסי", "תיובתא"]) ∧
    (certain a true = certain a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SpeakingAndPregnancyInTheExchange
