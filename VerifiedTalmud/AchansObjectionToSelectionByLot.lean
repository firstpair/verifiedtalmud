import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43b:5–7. Achan proposes a binary draw. Whichever way it falls exactly one leader is selected, independently of any allegation. Joshua requests acknowledgment. In the two-leader illustration even if neither admits guilt, the draw still selects one. Selection therefore cannot force an admission. -/
namespace Talmud.AchansObjectionToSelectionByLot
open Catalog

def paragraph5 : List String := ["גמ׳", "ת\"ר", "נא", "אין", "נא", "אלא", "לשון", "בקשה"]
def paragraph6 : List String := ["בשעה", "שאמר", "הקב\"ה", "ליהושע", "(יהושע", "ז,", "יא)", "חטא", "ישראל", "אמר", "לפניו", "רבש\"ע", "מי", "חטא", "אמר", "ליה", "וכי", "דילטור", "אני", "לך", "הפל", "גורלות", "הלך", "והפיל", "גורלות", "ונפל", "הגורל", "על", "עכן", "אמר", "לו", "יהושע", "בגורל", "אתה", "בא", "עלי", "אתה", "ואלעזר", "הכהן", "שני", "גדולי", "הדור", "אתם", "אם", "אני", "מפיל", "עליכם", "גורל", "על", "אחד", "מכם", "הוא", "נופל", "אמר", "לו", "בבקשה", "ממך", "אל", "תוציא", "לעז", "על", "הגורלות", "שעתידה", "ארץ", "ישראל", "שתתחלק", "בגורל", "שנאמר", "(במדבר", "כו,", "נה)", "אך", "בגורל", "יחלק", "את", "הארץ"]
def paragraph7 : List String := ["תן", "תודה", "אמר", "רבינא", "שחודי", "שחדיה", "במילי", "כלום", "נבקש", "ממך", "אלא", "הודאה", "תן", "לו", "תודה", "והיפטר", "מיד", "ויען", "עכן", "את", "יהושע", "ויאמר", "אמנה", "אנכי", "חטאתי", "לה'", "אלהי", "ישראל", "וכזאת", "וכזאת", "עשיתי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev chosen138 (draw first : Bool) := draw == first

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 11).take 1 = ["ליהושע"]) else
  if p = «achan» then decide ((words.drop 36).take 1 = ["עכן"]) else
  if p = «elazar» then decide ((words.drop 45).take 2 = ["ואלעזר", "הכהן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph7.drop 3).take 1 = ["רבינא"]) else
  false

theorem textualCase (d : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «joshua» = true ∧
     inPassage «achan» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 33).take 4 = ["ונפל", "הגורל", "על", "עכן"] ∧
     (words.drop 44).take 7 = ["אתה", "ואלעזר", "הכהן", "שני", "גדולי", "הדור", "אתם"] ∧
     (words.drop 56).take 5 = ["על", "אחד", "מכם", "הוא", "נופל"]) ∧
    (chosen138 d true ≠ chosen138 d false ∧ (chosen138 d true || chosen138 d false) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «joshua» = true ∧
     inPassage «achan» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 2).take 6 = ["נא", "אין", "נא", "אלא", "לשון", "בקשה"] ∧
     (words.drop 65).take 5 = ["אל", "תוציא", "לעז", "על", "הגורלות"] ∧
     (words.drop 106).take 3 = ["אמנה", "אנכי", "חטאתי"]) ∧
    (∃ admits : Bool, admits = false ∧ (chosen138 d true || chosen138 d false) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AchansObjectionToSelectionByLot
