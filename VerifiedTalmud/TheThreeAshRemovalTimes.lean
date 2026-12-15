import VerifiedTalmud.Catalog
/-! 86b:6. Assume the first watch ends before midnight and the ordinary call follows midnight. The times are relative markers without assigned clock hours. Use the reported strict ordering of crowd arrival and the call as the premise. -/
namespace Talmud.TheThreeAshRemovalTimes
open Catalog

def words : List String := ["הלכך", "כל", "יומא", "מקרות", "הגבר", "סגי", "ביום", "הכיפורים", "משום", "חולשא", "דכהן", "גדול", "מחצות", "ברגלים", "דנפישי", "קרבנות", "דקדמי", "אתו", "ישראל", "מאשמורת", "הראשונה", "כדקתני", "סיפא", "לא", "היתה", "קריית", "הגבר", "מגעת", "עד", "שהיתה", "עזרה", "מלאה", "מישראל"]

abbrev earlier (hour threshold : Nat) := hour < threshold

theorem textualCase (w m c : Nat) :
    ((words.drop 1).take 5 = ["כל", "יומא", "מקרות", "הגבר", "סגי"] ∧
     (words.drop 6).take 7 = ["ביום", "הכיפורים", "משום", "חולשא", "דכהן", "גדול", "מחצות"] ∧
     (words.drop 13).take 8 = ["ברגלים", "דנפישי", "קרבנות", "דקדמי", "אתו", "ישראל", "מאשמורת", "הראשונה"]) ∧
    (w < m → m < c → earlier w c ∧ c-w = (m-w)+(c-m)) := by
  refine ⟨by decide, ?_⟩
  unfold earlier
  omega

theorem consequence (fullTime call : Nat) :
    ((words.drop 23).take 10 = ["לא", "היתה", "קריית", "הגבר", "מגעת", "עד", "שהיתה", "עזרה", "מלאה", "מישראל"]) ∧
    (earlier fullTime call → ¬ earlier call fullTime ∧ 0 < call - fullTime) := by
  refine ⟨by decide, ?_⟩
  unfold earlier
  omega

end Talmud.TheThreeAshRemovalTimes
