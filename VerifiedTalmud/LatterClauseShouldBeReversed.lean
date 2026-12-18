import VerifiedTalmud.Catalog
/-! 2a:20. The flag says whether the clause is about exemption. For liability it should be reversed. -/
namespace Talmud.LatterClauseShouldBeReversed
open Catalog

def words : List String := ["בין", "שעשו", "ועשה", "עמהן", "כו':", "למה", "ליה", "למיתנא", "כל", "הני", "בשלמא", "רישא", "לא", "זו", "אף", "זו", "קתני", "אלא", "סיפא", "דלחיובא", "איפכא", "מיבעי", "ליה"]

abbrev orderOK3085 (exemption : Bool) : Bool := exemption

theorem textualCase  :
    ((words.drop 10).take 7 = ["בשלמא", "רישא", "לא", "זו", "אף", "זו", "קתני"]) ∧
    (orderOK3085 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["אלא", "סיפא", "דלחיובא", "איפכא", "מיבעי", "ליה"]) ∧
    (orderOK3085 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LatterClauseShouldBeReversed
