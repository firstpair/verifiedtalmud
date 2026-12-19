import VerifiedTalmud.Catalog
/-! 117a:5. Exiled. Levite camp. -/
namespace Talmud.ExileInWilderness
open Catalog

def words : List String := ["אין", "והא", "תניא", "(שמות", "כא,", "יג)", "ושמתי", "לך", "מקום", "בחייך", "מקום", "מקומך", "(שמות", "כא,", "יג)", "אשר", "ינוס", "שמה", "מלמד", "שמגלין", "במדבר", "להיכן", "גולין", "למחנה", "לויה"]

abbrev levite4761 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 3 = ["מלמד", "שמגלין", "במדבר"]) ∧
    (levite4761 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["להיכן", "גולין", "למחנה", "לויה"]) ∧
    (levite4761 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExileInWilderness
