import VerifiedTalmud.Catalog
/-! 10a:1–2. The flags mark common drunkenness and a time that lasts all night. Either leads a person to neglect the prayer; Rav Sheshet then objects that loosening one’s belt is no burden. The flags mark trouble in the world and dressing up. He removed his cloak in times of trouble and dressed in times of peace. Rav Ashi names him as Rav Kahana, but which Rav Kahana is not settled, so he is not named. -/
namespace Talmud.PrayerAttireInTroubleAndPeace
open Catalog

def paragraph1 : List String := ["התם", "לא", "שכיחא", "שכרות", "הכא", "שכיחא", "שכרות", "א\"נ", "במנחה", "כיון", "דקביעא", "לה", "זימנא", "מירתת", "ולא", "אתי", "למפשע", "ערבית", "כיון", "דכולא", "ליליא", "זמן", "ערבית", "לא", "מירתת", "ואתי", "למפשע", "מתקיף", "לה", "רב", "ששת", "טריחותא", "למיסר", "המייניה", "ועוד", "ליקו", "הכי", "וליצלי", "משום", "שנא'", "(עמוס", "ד,", "יב)", "הכון", "לקראת", "אלהיך", "ישראל"]
def paragraph2 : List String := ["רבא", "בר", "רב", "הונא", "רמי", "פוזמקי", "ומצלי", "אמר", "הכון", "לקראת", "וגו'", "רבא", "שדי", "גלימיה", "ופכר", "ידיה", "ומצלי", "אמר", "כעבדא", "קמיה", "מריה", "אמר", "רב", "אשי", "חזינא", "ליה", "לרב", "כהנא", "כי", "איכא", "צערא", "בעלמא", "שדי", "גלימיה", "ופכר", "ידיה", "ומצלי", "אמר", "כעבדא", "קמי", "מריה", "כי", "איכא", "שלמא", "לביש", "ומתכסי", "ומתעטף", "ומצלי", "אמר", "הכון", "לקראת", "אלהיך", "ישראל"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayNeglect (drunkennessCommon wholeNight : Bool) := drunkennessCommon || wholeNight
abbrev fitting (troubleInWorld dressedUp : Bool) := troubleInWorld != dressedUp

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 27).take 4 = ["מתקיף", "לה", "רב", "ששת"]) else
  if p = «rava» then decide ((words.drop 58).take 3 = ["רבא", "שדי", "גלימיה"]) else
  if p = «rav-ashi» then decide ((words.drop 68).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 9 = ["כיון", "דכולא", "ליליא", "זמן", "ערבית", "לא", "מירתת", "ואתי", "למפשע"]) ∧
    (mayNeglect d true = true ∧ mayNeglect false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 75).take 9 = ["כי", "איכא", "צערא", "בעלמא", "שדי", "גלימיה", "ופכר", "ידיה", "ומצלי"] ∧
     (words.drop 88).take 7 = ["כי", "איכא", "שלמא", "לביש", "ומתכסי", "ומתעטף", "ומצלי"]) ∧
    (fitting t d = true ↔ d = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.PrayerAttireInTroubleAndPeace
