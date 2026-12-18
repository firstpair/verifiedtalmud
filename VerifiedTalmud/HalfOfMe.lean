import VerifiedTalmud.Catalog
/-! 7a:12. The flag says whether the man offers half of himself. A man may marry two women. -/
namespace Talmud.HalfOfMe
open Catalog

def words : List String := ["א\"ל", "הכי", "השתא", "התם", "איתתא", "לבי", "תרי", "לא", "חזיא", "אלא", "גברא", "מי", "לא", "חזי", "לבי", "תרי", "וה\"ק", "לה", "דאי", "בעינא", "למינסב", "אחריתי", "נסיבנא"]

abbrev valid2959 (manBetrothsHalf : Bool) : Bool := manBetrothsHalf

theorem textualCase  :
    ((words.drop 3).take 6 = ["התם", "איתתא", "לבי", "תרי", "לא", "חזיא"]) ∧
    (valid2959 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["אלא", "גברא", "מי", "לא", "חזי", "לבי", "תרי"]) ∧
    (valid2959 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfOfMe
