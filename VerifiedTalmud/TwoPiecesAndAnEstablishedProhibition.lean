import VerifiedTalmud.Catalog
/-! 23a:11. Established means forbidden fat was definitely among the pieces. Which piece was eaten remains uncertain. Test sufficiency of atonement and forgiveness in these cases alone. -/
namespace Talmud.TwoPiecesAndAnEstablishedProhibition
open Catalog

def words : List String := ["ואי", "איתמר", "הני", "תרתי", "הוה", "אמינא", "הני", "תרתי", "הוא", "דסגי", "להון", "בכפרה", "וסליחה", "דלא", "איקבע", "איסורא", "אבל", "שתי", "חתיכות", "אחת", "של", "חלב", "ואחת", "של", "שומן", "דאיקבע", "איסורא", "לא", "סגי", "ליה", "בכפרה", "וסליחה", "קמ\"ל", "דלא", "שנא"]

abbrev enough (rejectDistinction established : Bool) := rejectDistinction || !established

theorem textualCase (e : Bool) :
    ((words.drop 13).take 3 = ["דלא", "איקבע", "איסורא"] ∧
     (words.drop 16).take 11 = ["אבל", "שתי", "חתיכות", "אחת", "של", "חלב", "ואחת", "של", "שומן", "דאיקבע", "איסורא"]) ∧
    (enough false e ≠ enough true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 27).take 8 = ["לא", "סגי", "ליה", "בכפרה", "וסליחה", "קמ\"ל", "דלא", "שנא"]) ∧
    (enough true e = true ∧ enough true e = enough true (!e)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoPiecesAndAnEstablishedProhibition
