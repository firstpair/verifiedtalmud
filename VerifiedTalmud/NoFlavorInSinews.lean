import VerifiedTalmud.Catalog
/-! 99b:10. He asked. Sinews give no flavor. -/
namespace Talmud.NoFlavorInSinews
open Catalog

def words : List String := ["אמר", "ליה", "הדר", "עייליה", "לקמיה", "אמר", "מאן", "האי", "דקא", "מצער", "לי", "זיל", "אימא", "ליה", "למאן", "דיתיב", "אבבא", "אין", "בגידין", "בנותן", "טעם"]

abbrev flavor3823 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 6 = ["אמר", "מאן", "האי", "דקא", "מצער", "לי"]) ∧
    (flavor3823 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אין", "בגידין", "בנותן", "טעם"]) ∧
    (flavor3823 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFlavorInSinews
