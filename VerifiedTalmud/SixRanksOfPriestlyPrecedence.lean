import VerifiedTalmud.Catalog
/-! 13a:13. The list starts with consecration by oil and then by the additional garments. The next two entries identify the reasons for stepping down. Preserve the distinction between emission and blemish. Both former incumbents precede the priest anointed for war and the deputy. -/
namespace Talmud.SixRanksOfPriestlyPrecedence
open Catalog

def words : List String := ["משוח", "בשמן", "המשחה", "קודם", "למרובה", "בגדים", "מרובה", "בגדים", "קודם", "למשיח", "שעבר", "מחמת", "קריו", "משיח", "שעבר", "מחמת", "קריו", "קודם", "לעבר", "מחמת", "מומו", "עבר", "מחמת", "מומו", "קודם", "למשוח", "מלחמה", "משוח", "מלחמה", "קודם", "לסגן"]

abbrev order626 := ["oil","garments","emission","blemish","war","deputy"]
abbrev earlier626 (a b : String) := order626.idxOf a < order626.idxOf b

theorem textualCase  :
    ((words.drop 0).take 6 = ["משוח", "בשמן", "המשחה", "קודם", "למרובה", "בגדים"] ∧
     (words.drop 6).take 7 = ["מרובה", "בגדים", "קודם", "למשיח", "שעבר", "מחמת", "קריו"]) ∧
    (earlier626 "oil" "garments" ∧ earlier626 "garments" "emission" ∧ order626.idxOf "emission" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["משיח", "שעבר", "מחמת", "קריו", "קודם", "לעבר", "מחמת", "מומו"] ∧
     (words.drop 27).take 4 = ["משוח", "מלחמה", "קודם", "לסגן"]) ∧
    (earlier626 "emission" "blemish" ∧ earlier626 "blemish" "war" ∧ earlier626 "war" "deputy" ∧ earlier626 "emission" "deputy") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixRanksOfPriestlyPrecedence
