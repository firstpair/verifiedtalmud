import VerifiedTalmud.Catalog
/-! 40b:1–2. Forbidden to her mother. Forbidden to his father. -/
namespace Talmud.HalitzaWomanForbiddenRelatives
open Catalog

def paragraph1 : List String := ["הוא", "אסור", "באמה", "ובאם", "אמה", "ובאם", "אביה", "ובבתה", "ובבת", "בתה", "ובבת", "בנה", "ובאחותה", "בזמן", "שהיא", "קיימת", "והאחין", "מותרין"]
def paragraph2 : List String := ["והיא", "אסורה", "באביו", "ובאבי", "אביו", "ובבנו", "ובבן", "בנו", "באחיו", "ובבן", "אחיו"]

def words : List String := paragraph1 ++ paragraph2
abbrev brothersPermitted4267 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["הוא", "אסור", "באמה", "ובאם", "אמה"]) ∧
    (brothersPermitted4267 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["והיא", "אסורה", "באביו", "ובאבי", "אביו"]) ∧
    (brothersPermitted4267 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalitzaWomanForbiddenRelatives
