import VerifiedTalmud.Catalog
/-! 11b:13–14. Track only the examination at issue in the contrast between a fixed cycle and handling pure items. Hold the fixed cycle constant and vary handling in the explanation given here. -/
namespace Talmud.TheScopeOfThePurityPresumption
open Catalog

def paragraph13 : List String := ["מאי", "קמ\"ל", "תנינא", "כל", "הנשים", "בחזקת", "טהרה", "לבעליהן", "אי", "ממתני'", "הוה", "אמינא", "הני", "מילי", "באשה", "שיש", "לה", "וסת", "אבל", "אשה", "שאין", "לה", "וסת", "בעיא", "בדיקה"]
def paragraph14 : List String := ["והא", "מתני'", "באשה", "שיש", "לה", "וסת", "עסקינן", "מתני'", "בין", "שיש", "לה", "וסת", "בין", "אין", "לה", "וסת", "והא", "קמ\"ל", "דאע\"ג", "דיש", "לה", "וסת", "מגו", "דבעיא", "בדיקה", "לטהרות", "בעיא", "נמי", "בדיקה", "לבעלה"]

def words : List String := paragraph13 ++ paragraph14
abbrev narrow (fixed handles : Bool) := !fixed || handles
abbrev clarified (_fixed handles : Bool) := handles

theorem textualCase (f h : Bool) :
    ((words.drop 12).take 13 = ["הני", "מילי", "באשה", "שיש", "לה", "וסת", "אבל", "אשה", "שאין", "לה", "וסת", "בעיא", "בדיקה"] ∧
     (words.drop 33).take 8 = ["בין", "שיש", "לה", "וסת", "בין", "אין", "לה", "וסת"]) ∧
    (narrow f h ≠ clarified f h ↔ f = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 43).take 12 = ["דאע\"ג", "דיש", "לה", "וסת", "מגו", "דבעיא", "בדיקה", "לטהרות", "בעיא", "נמי", "בדיקה", "לבעלה"]) ∧
    (clarified true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheScopeOfThePurityPresumption
