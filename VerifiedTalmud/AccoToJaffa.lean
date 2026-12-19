import VerifiedTalmud.Catalog
/-! 30b:1–7. Land dwellers. Ends on land. -/
namespace Talmud.AccoToJaffa
open Catalog

def paragraph1 : List String := ["ההולכים", "מעכו", "ליפו", "דהלין", "יושבי", "יבשה", "נינהו", "אלא", "ממי", "שדרכן", "לפרש"]
def paragraph2 : List String := ["ומאן", "דמתני", "אסיפא", "מתני", "הכי", "הנודר", "מיושבי", "יבשה", "אסור", "ביורדי", "הים", "ולא", "באלו", "ההולכים", "מעכו", "ליפו", "בלבד", "אלא", "אפילו", "במי", "שדרכו", "לפרש", "הואיל", "וסופו", "ליבשה", "סליק"]
def paragraph3 : List String := ["מתני׳", "הנודר", "מרואי", "החמה", "אסור", "אף", "בסומין", "שלא", "נתכוון", "זה", "אלא", "למי", "שהחמה", "רואה", "אותן"]
def paragraph4 : List String := ["גמ׳", "מאי", "טעמא", "מדלא", "קאמר", "מן", "הרואין", "לאפוקי", "דגים", "ועוברים"]
def paragraph5 : List String := ["מתני׳", "הנודר", "משחורי", "הראש", "אסור", "בקרחין", "ובעלי", "שיבות", "ומותר", "בנשים", "ובקטנים", "שאין", "נקראין", "שחורי", "הראש", "אלא", "אנשים"]
def paragraph6 : List String := ["גמ׳", "מאי", "טעמא", "מדלא", "קאמר", "מבעלי", "שיער"]
def paragraph7 : List String := ["ומותר", "בנשים", "ובקטנים", "שאין", "נקראין", "שחורי", "הראש", "אלא", "אנשים", "מאי", "טעמא", "אנשים", "זימנין", "דמיכסו", "רישייהו", "וזימנין", "דמגלו", "רישייהו", "אבל", "נשים", "לעולם", "מיכסו", "וקטנים", "לעולם", "מיגלו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev land5493 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["ההולכים", "מעכו", "ליפו", "דהלין", "יושבי", "יבשה", "נינהו"]) ∧
    (land5493 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["הואיל", "וסופו", "ליבשה", "סליק"]) ∧
    (land5493 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AccoToJaffa
