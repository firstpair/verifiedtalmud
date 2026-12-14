import VerifiedTalmud.Catalog
/-! 112a:13–16. The first flag marks the deer comparison and the second that the land flows with milk and honey. Rav Ḥisda says the land expands like a deer’s skin; the verse adds that its fruits are rich, unlike lean deer flesh. The flags mark reaching the land, ordination, and sitting on the council that intercalates the year. Only all three meet the three curses on false prophets in Ezekiel. -/
namespace Talmud.LandLikeADeer
open Catalog

def paragraph13 : List String := ["אמר", "רב", "חסדא", "מאי", "דכתיב", "(ירמיהו", "ג,", "יט)", "ואתן", "לך", "ארץ", "חמדה", "נחלת", "צבי", "למה", "ארץ", "ישראל", "נמשלה", "לצבי", "לומר", "לך", "מה", "צבי", "זה", "אין", "עורו", "מחזיק", "בשרו", "אף", "ארץ", "ישראל", "אינה", "מחזקת", "פירותיה", "דבר", "אחר", "מה", "צבי", "זה", "קל", "מכל", "החיות", "אף", "ארץ", "ישראל", "קלה", "מכל", "הארצות", "לבשל", "את", "פירותיה"]
def paragraph14 : List String := ["אי", "מה", "צבי", "זה", "קל", "ואין", "בשרו", "שמן", "אף", "ארץ", "ישראל", "קלה", "לבשל", "ואין", "פירותיה", "שמנים", "תלמוד", "לומר", "זבת", "חלב", "ודבש", "שמנים", "מחלב", "ומתוקים", "מדבש"]
def paragraph15 : List String := ["רבי", "אלעזר", "כי", "הוה", "סליק", "לארץ", "ישראל", "אמר", "פלטי", "לי", "מחדא", "כי", "סמכוהו", "אמר", "פלטי", "לי", "מתרתי", "כי", "אותבוהו", "בסוד", "העיבור", "אמר", "פלטי", "לי", "מתלת"]
def paragraph16 : List String := ["שנאמר", "(יחזקאל", "יג,", "ט)", "והיתה", "ידי", "אל", "הנביאים", "החוזים", "שוא", "וגו'", "בסוד", "עמי", "לא", "יהיו", "זה", "סוד", "עיבור", "ובכתב", "בית", "ישראל", "לא", "יכתבו", "זה", "סמיכה", "ואל", "אדמת", "ישראל", "לא", "יבואו", "כמשמעו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev fruitsRich (likeDeer flowsMilkHoney : Bool) := !likeDeer || flowsMilkHoney
abbrev escapedAll (arrived ordained intercalation : Bool) := arrived && ordained && intercalation

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 76).take 4 = ["רבי", "אלעזר", "כי", "הוה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 72).take 4 = ["שמנים", "מחלב", "ומתוקים", "מדבש"]) ∧
    (fruitsRich true m = m ∧ fruitsRich false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 98).take 3 = ["פלטי", "לי", "מתלת"]) ∧
    (escapedAll true true true = true ∧ escapedAll a o false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.LandLikeADeer
