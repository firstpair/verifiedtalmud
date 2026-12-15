import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 104b:13. Compare crop values in the same units. Track only the increase over the expected sesame yield. Following the objection, allow any positive cultivator share strictly below the surplus. The fragment fixes no numerical ratio. -/
namespace Talmud.SurplusFromWheatInsteadOfSesame
open Catalog

def words : List String := ["ההוא", "גברא", "דקביל", "ארעא", "לשומשמי", "זרעא", "חיטי", "עבדא", "חיטי", "טפי", "מן", "שומשמי", "סבר", "רבינא", "למימר", "יהיב", "ליה", "שבחא", "דביני", "ביני", "אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "אטו", "הוא", "אשבח", "ארעא", "לא", "אשבחה"]

abbrev excess (wheat sesame : Nat) := wheat - sesame
abbrev shares (wheat sesame tenant : Nat) := (tenant, excess wheat sesame - tenant)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 22).take 3 = ["רב", "אחא", "מדפתי"]) else
  false

theorem textualCase (s w : Nat) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 5).take 7 = ["זרעא", "חיטי", "עבדא", "חיטי", "טפי", "מן", "שומשמי"] ∧
     (words.drop 12).take 8 = ["סבר", "רבינא", "למימר", "יהיב", "ליה", "שבחא", "דביני", "ביני"]) ∧
    (s < w → shares w s (excess w s) = (w-s,0)) := by
  refine ⟨by decide, ?_⟩
  simp [shares, excess]

theorem consequence (w s t : Nat) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 22).take 10 = ["רב", "אחא", "מדפתי", "לרבינא", "אטו", "הוא", "אשבח", "ארעא", "לא", "אשבחה"]) ∧
    (0 < t → t < excess w s → (shares w s t).1 + (shares w s t).2 = excess w s ∧ 0 < (shares w s t).2) := by
  refine ⟨by decide, ?_⟩
  simp; omega

end Talmud.SurplusFromWheatInsteadOfSesame
