import VerifiedTalmud.Catalog
/-! 9a:4–5. The second flag records whether the space measures four by four handbreadths. Rav Ḥama bar Gurya’s report from Rav does not depend on it. Rav Yehuda in the name of Rav refers the teaching to an alley threshold half roofed toward the inside. -/
namespace Talmud.ThresholdOfTheAlley
open Catalog

def paragraph4 : List String := ["וכי", "תימא", "דלית", "ביה", "ד'", "על", "ד'", "והאמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "תוך", "הפתח", "אע\"פ", "שאין", "בו", "ד'", "על", "ד'", "צריך", "לחי", "אחר", "להתירו"]
def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הכא", "באיסקופת", "מבוי", "עסקינן", "חציו", "מקורה", "וחציו", "שאינו", "מקורה", "וקירויו", "כלפי", "פנים", "פתח", "פתוח", "כלפנים", "פתח", "נעול", "כלחוץ"]

def words : List String := paragraph4 ++ paragraph5
abbrev needsPost (withinOpening fourByFour : Bool) := withinOpening
abbrev asInside (doorOpen : Bool) := doorOpen

def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 9).take 3 = ["חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "תוך"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 28).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 22).take 4 = ["צריך", "לחי", "אחר", "להתירו"]) ∧
    (needsPost true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 43).take 6 = ["פתח", "פתוח", "כלפנים", "פתח", "נעול", "כלחוץ"]) ∧
    (asInside d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThresholdOfTheAlley
