import VerifiedTalmud.Catalog
/-! 60a:9. No. Only if informed. -/
namespace Talmud.NoMixingWineLees
open Catalog

def words : List String := ["ואין", "מערבין", "שמרי", "יין", "ביין", "אבל", "נותן", "לו", "את", "שמריו", "(וכו'):", "והא", "אמרת", "רישא", "אין", "מערבין", "כלל", "וכי", "תימא", "מאי", "נותן", "לו", "את", "שמריו", "דקא", "מודע", "ליה", "הא", "מדקתני", "סיפא", "לא", "ימכרנו", "בחנות", "אלא", "א\"כ", "מודיעו", "ולא", "לתגר", "אע\"פ", "שמודיעו", "מכלל", "דרישא", "אע\"ג", "דלא", "מודע", "ליה"]

abbrev mix4720 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואין", "מערבין", "שמרי", "יין", "ביין"]) ∧
    (mix4720 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 6 = ["לא", "ימכרנו", "בחנות", "אלא", "א\"כ", "מודיעו"]) ∧
    (mix4720 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoMixingWineLees
