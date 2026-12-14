import VerifiedTalmud.Catalog
/-! 24b:9–10. The first flag marks the sneeze, the second waiting until the wind passes. The first flag marks hearing this teaching, the second coming for it. The English names Rabbi Abba; the Hebrew here does not. -/
namespace Talmud.SneezingDuringPrayer
open Catalog

def paragraph9 : List String := ["אזל", "אשכחיה", "לתנא", "דקתני", "קמיה", "דרב", "יהודה", "היה", "עומד", "בתפלה", "ונתעטש", "ממתין", "עד", "שיכלה", "הרוח", "וחוזר", "ומתפלל", "איכא", "דאמרי", "היה", "עומד", "בתפלה", "ובקש", "להתעטש", "מרחיק", "לאחריו", "ד'", "אמות", "ומתעטש", "וממתין", "עד", "שיכלה", "הרוח", "וחוזר", "ומתפלל", "ואומר", "רבש\"ע", "יצרתנו", "נקבים", "נקבים", "חלולים", "חלולים", "גלוי", "וידוע", "לפניך", "חרפתנו", "וכלימתנו", "בחיינו", "ובאחריתנו", "רמה", "ותולעה", "ומתחיל", "ממקום", "שפסק"]
def paragraph10 : List String := ["אמר", "ליה", "אילו", "לא", "באתי", "אלא", "לשמוע", "דבר", "זה", "דיי:"]

def words : List String := paragraph9 ++ paragraph10
abbrev resumesPrayer (sneezed waited : Bool) := sneezed && waited
abbrev worthTheJourney (heardTeaching cameForIt : Bool) := heardTeaching && cameForIt

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["קמיה", "דרב", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 6 = ["ממתין", "עד", "שיכלה", "הרוח", "וחוזר", "ומתפלל"]) ∧
    (resumesPrayer true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 56).take 7 = ["אילו", "לא", "באתי", "אלא", "לשמוע", "דבר", "זה"]) ∧
    (worthTheJourney true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SneezingDuringPrayer
