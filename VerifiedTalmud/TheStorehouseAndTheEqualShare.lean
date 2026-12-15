import VerifiedTalmud.Catalog
/-! 24a:9. Compare the last word of the door clause with the earlier description of a storehouse full of wheat. Assume equal whole-unit shares for a positive number of recipients. Model the restriction on preference, leaving distribution details unspecified. -/
namespace Talmud.TheStorehouseAndTheEqualShare
open Catalog

def words : List String := ["אתא", "דביתהו", "אמרה", "לה", "לברתיה", "מאי", "אייתי", "אבוך", "אמרה", "לה", "כל", "מה", "דאייתי", "באכלבא", "שדיתיה", "אתיא", "למיפתח", "בבא", "דאכלבא", "חזת", "אכלבא", "דמליא", "חיטי", "וקא", "נפקא", "בצינורא", "דדשא", "ולא", "מיפתח", "בבא", "מחיטי", "אזלא", "ברתיה", "לבי", "מדרשא", "אמרה", "ליה", "בא", "וראה", "מה", "עשה", "לך", "אוהבך", "אמר", "לה", "העבודה", "הרי", "הן", "הקדש", "עליך", "ואין", "לך", "בהן", "אלא", "כאחד", "מעניי", "ישראל"]

abbrev share (wheat people : Nat) := wheat / people
abbrev privileged (received wheat people : Nat) := share wheat people < received

theorem textualCase  :
    ((words.drop 19).take 4 = ["חזת", "אכלבא", "דמליא", "חיטי"] ∧
     (words.drop 27).take 4 = ["ולא", "מיפתח", "בבא", "מחיטי"]) ∧
    (words.contains "חיטי" = true ∧ words.contains "מחיטי" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n r w : Nat) :
    ((words.drop 46).take 11 = ["הרי", "הן", "הקדש", "עליך", "ואין", "לך", "בהן", "אלא", "כאחד", "מעניי", "ישראל"]) ∧
    (0 < n → (¬ privileged r w n ↔ r ≤ share w n)) := by
  refine ⟨by decide, ?_⟩
  unfold privileged; omega

end Talmud.TheStorehouseAndTheEqualShare
