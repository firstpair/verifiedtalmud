import VerifiedTalmud.Catalog
/-! 14a:1–2. The flags mark legal acute mourning and distraction by grief. If only legal mourning counted, a priest whose divorced wife died would serve. The questioner, Rav Adda bar Ahava, is not named because the catalog has two of that name. Mourning does not take effect on a divorced wife, yet he is troubled by her death, and that alone bars him. -/
namespace Talmud.MournerHighPriestDistracted
open Catalog

def paragraph1 : List String := ["לומר", "שאינו", "עובד", "כל", "היום", "גזירה", "שמא", "יאכל", "א\"ל", "רב", "אדא", "בר", "אהבה", "לרבא", "ומי", "גזר", "רבי", "יהודה", "שמא", "יאכל", "והתנן", "ר'", "יהודה", "אומר", "אף", "אשה", "אחרת", "מתקינין", "לו", "שמא", "תמות", "אשתו", "ואי", "מייתא", "אשתו", "עביד", "עבודה", "ולא", "גזר", "רבי", "יהודה", "שמא", "יאכל", "אמר", "ליה", "הכי", "השתא", "התם", "כיון", "דיום", "הכפורים", "הוא", "דכולי", "עלמא", "לא", "קא", "אכלי", "הוא", "נמי", "לא", "אתי", "למיכל", "הכא", "דכולי", "עלמא", "אכלי", "הוא", "נמי", "אתי", "למיכל"]
def paragraph2 : List String := ["וכי", "האי", "גוונא", "מי", "חיילא", "עליה", "אנינות", "והא", "מיגרשא", "נהי", "דאנינות", "לא", "חייל", "עליה", "אטרודי", "מי", "לא", "מיטריד"]

def words : List String := paragraph1 ++ paragraph2
abbrev barredFromService (acuteMourner distracted : Bool) := acuteMourner || distracted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["לרבא", "ומי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 4 = ["ומי", "גזר", "רבי", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["ומי", "גזר", "רבי", "יהודה", "שמא", "יאכל"]) ∧
    (barredFromService false false = false ∧ barredFromService true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 79).take 9 = ["נהי", "דאנינות", "לא", "חייל", "עליה", "אטרודי", "מי", "לא", "מיטריד"]) ∧
    (barredFromService m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MournerHighPriestDistracted
