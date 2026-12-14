import VerifiedTalmud.Catalog
/-! 6a:13–15. The flags mark whether the practice to be learned and its proposed source apply for all generations. A true flag takes it as the burnt offering of appearance, the view assigned to the House of Shammai. A false flag takes it as the daily offering. -/
namespace Talmud.LastingPrecedentAndDesertOffering
open Catalog

def paragraph13 : List String := ["ודקאמרת", "נילף", "מנשיאים", "דנין", "דבר", "הנוהג", "לדורות", "מדבר", "הנוהג", "לדורות", "ואין", "דנין", "דבר", "הנוהג", "לדורות", "מדבר", "שאינו", "נוהג", "לדורות"]
def paragraph14 : List String := ["ובית", "הלל", "מאי", "שנא", "חגיגה", "דישנה", "לפני", "הדיבור", "דכתיב", "(שמות", "כד,", "ה)", "ויזבחו", "זבחים", "שלמים", "ראייה", "נמי", "הכתיב", "(שמות", "כד,", "ה)", "ויעלו", "עולות"]
def paragraph15 : List String := ["קסברי", "בית", "הלל", "עולה", "שהקריבו", "ישראל", "במדבר", "עולת", "תמיד", "הואי", "ובית", "שמאי", "סברי", "עולה", "שהקריבו", "ישראל", "במדבר", "עולת", "ראייה", "הואי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev derivable (targetLasting sourceLasting : Bool) := !targetLasting || sourceLasting
abbrev appearanceBeforeSinai (wasAppearance : Bool) := wasAppearance

theorem textualCase (s : Bool) :
    ((words.drop 10).take 9 = ["ואין", "דנין", "דבר", "הנוהג", "לדורות", "מדבר", "שאינו", "נוהג", "לדורות"]) ∧
    (derivable true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 49).take 3 = ["עולת", "תמיד", "הואי"] ∧
     (words.drop 59).take 3 = ["עולת", "ראייה", "הואי"]) ∧
    (appearanceBeforeSinai a ≠ appearanceBeforeSinai b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LastingPrecedentAndDesertOffering
