import VerifiedTalmud.Catalog
/-! 97b:13–16. Twenty-eight less a cubit on each side leaves twenty-six. Twenty-six less a cubit on each side leaves twenty-four for the arrangement of wood. -/
namespace Talmud.MeasuringTheAltarTop
open Catalog

def paragraph13 : List String := ["וכי", "תימא", "כיון", "דלא", "הוי", "אמה", "לא", "חשיב", "ליה", "מקום", "קרנות", "אמה", "מזה", "ואמה", "מזה", "נמצא", "עשרים", "ושש", "על", "עשרים", "ושש"]
def paragraph14 : List String := ["עשרין", "ושבע", "הוו", "לא", "דק"]
def paragraph15 : List String := ["מקום", "הילוך", "רגלי", "הכהנים", "אמה", "מזה", "ואמה", "מזה", "נמצא", "עשרים", "וארבע", "על", "עשרים", "וארבע", "מקום", "המערכה", "עשרים", "וחמשה", "הואי"]
def paragraph16 : List String := ["וכי", "תימא", "הכא", "נמי", "לא", "דק", "והא", "כתיב", "(יחזקאל", "מג,", "טז)", "והאריאל", "שתים", "עשרה", "אורך", "בשתים", "עשרה", "רוחב", "רבוע", "יכול", "שאינו", "אלא", "שתים", "עשרה", "על", "שתים", "עשרה", "כשהוא", "אומר", "אל", "ארבעת", "רבעיו", "מלמד", "שבאמצע", "הוא", "מודד", "שתים", "עשרה", "אמה", "לכל", "רוח", "ורוח"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev inner (outer margin : Nat) : Nat := outer - margin - margin

theorem textualCase  :
    ((words.drop 15).take 6 = ["נמצא", "עשרים", "ושש", "על", "עשרים", "ושש"]) ∧
    (inner 28 1 = 26) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["נמצא", "עשרים", "וארבע", "על", "עשרים", "וארבע"]) ∧
    (inner 26 1 = 24 ∧ inner 28 2 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasuringTheAltarTop
