import VerifiedTalmud.Catalog
/-! 50a:8. Extract the stated requirements following each act after the initial document. The final clause declares finality after halitza. Neither of the two earlier requirements is repeated here. -/
namespace Talmud.ThreeSequencesBeginningWithADivorceDocument
open Catalog

def words : List String := ["נתן", "גט", "ועשה", "מאמר", "צריכה", "גט", "וחליצה", "נתן", "גט", "ובעל", "צריכה", "גט", "וחליצה", "נתן", "גט", "וחלץ", "אין", "אחר", "חליצה", "כלום"]

abbrev remaining68 (action : String) := ((words.drop (words.idxOf action + 1)).take 3)

theorem textualCase  :
    ((words.drop 0).take 7 = ["נתן", "גט", "ועשה", "מאמר", "צריכה", "גט", "וחליצה"] ∧
     (words.drop 7).take 6 = ["נתן", "גט", "ובעל", "צריכה", "גט", "וחליצה"]) ∧
    (remaining68 "מאמר" = ["צריכה","גט","וחליצה"] ∧ remaining68 "ובעל" = remaining68 "מאמר") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["נתן", "גט", "וחלץ", "אין", "אחר", "חליצה", "כלום"]) ∧
    (words.drop (words.idxOf "וחלץ" + 1) = ["אין","אחר","חליצה","כלום"] ∧ remaining68 "וחלץ" ≠ remaining68 "מאמר") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSequencesBeginningWithADivorceDocument
