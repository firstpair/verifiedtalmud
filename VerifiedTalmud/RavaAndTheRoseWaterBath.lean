import VerifiedTalmud.Catalog
/-! 65a:3–4. Rava knew that he did not worship idols. The first flag marks the festival day, the second an idolater; a gift to one who does not worship idols is allowed even on the festival. Bar Sheshakh (בר שישך) has no catalog entry and is not named. Rava answered Amen and bar Sheshakh’s own eye burst. The flags mark the one who wished evil and the Amen. -/
namespace Talmud.RavaAndTheRoseWaterBath
open Catalog

def paragraph3 : List String := ["רבא", "אמטי", "ליה", "קורבנא", "לבר", "שישך", "ביום", "אידם", "אמר", "ידענא", "ביה", "דלא", "פלח", "לעבודת", "כוכבים", "אזל", "אשכחיה", "דיתיב", "עד", "צואריה", "בוורדא", "וקיימן", "זונות", "ערומות", "קמיה", "א\"ל", "אית", "לכו", "כה\"ג", "לעלמא", "דאתי", "א\"ל", "דידן", "עדיפא", "טפי", "מהאי", "א\"ל", "טפי", "מהאי", "מי", "הוה", "א\"ל", "אתון", "איכא", "עלייכו", "אימתא", "דמלכותא", "אנן", "לא", "תיהוי", "עלן", "אימתא", "דמלכותא", "א\"ל", "אנא", "מיהא", "מאי", "אימתא", "דמלכותא", "איכא", "עלי"]
def paragraph4 : List String := ["עד", "דיתבי", "אתא", "ההוא", "פריסתקא", "דמלכא", "א\"ל", "קום", "דקבעי", "לך", "מלכא", "כי", "נפיק", "ואזיל", "א\"ל", "עינא", "דבעי", "למיחזי", "לכו", "בישותא", "תיפקע", "א\"ל", "רבא", "אמן", "פקע", "עיניה", "דבר", "שישך"]

def words : List String := paragraph3 ++ paragraph4
abbrev giftAllowed (festival idolater : Bool) : Bool := !festival || !idolater
abbrev eyeBursts (wishesEvil amen : Bool) : Bool := wishesEvil && amen

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמטי", "ליה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 8 = ["ידענא", "ביה", "דלא", "פלח", "לעבודת", "כוכבים", "אזל", "אשכחיה"]) ∧
    (giftAllowed f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 82).take 7 = ["א\"ל", "רבא", "אמן", "פקע", "עיניה", "דבר", "שישך"]) ∧
    (eyeBursts true true = true ∧ eyeBursts true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndTheRoseWaterBath
