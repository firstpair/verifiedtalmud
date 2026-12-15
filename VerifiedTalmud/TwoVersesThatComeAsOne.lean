import VerifiedTalmud.Catalog
/-! 45a:5–8. The first flag says each verse is needed for its own case, the second that both teach the same lesson. For the Rabbis each is necessary, so they teach a general rule. For Rabbi Akiva both teach that the permitted joins the forbidden; two verses that come as one do not teach. -/
namespace Talmud.TwoVersesThatComeAsOne
open Catalog

def paragraph5 : List String := ["אמרי", "הנהו", "מיצריך", "צריכי"]
def paragraph6 : List String := ["ור\"ע", "מאי", "צריכי", "בשלמא", "אי", "כתב", "רחמנא", "בחטאת", "לא", "גמר", "נזיר", "מינה", "דחולין", "מקדשים", "לא", "גמרינן", "אלא", "לכתוב", "רחמנא", "בנזיר", "ותיתי", "חטאת", "ותגמור", "מיניה", "דהא", "כל", "איסורין", "שבתורה", "קא", "גמר", "מנזיר"]
def paragraph7 : List String := ["ורבנן", "אמרי", "לך", "מיצרך", "צריכי", "חטאת", "להיתר", "מצטרף", "לאיסור", "וחולין", "מקדשים", "לא", "גמר", "ומשרת", "ליתן", "טעם", "כעיקר", "ומכאן", "אתה", "דן", "לכל", "התורה", "כולה"]
def paragraph8 : List String := ["ור'", "עקיבא", "תרוייהו", "להיתר", "מצטרף", "לאיסור", "והוו", "להו", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev teachesGenerally (bothNeeded sameLesson : Bool) : Bool := bothNeeded || !sameLesson

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 59).take 1 = ["עקיבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 3 = ["הנהו", "מיצריך", "צריכי"]) ∧
    (teachesGenerally true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 70).take 7 = ["וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (teachesGenerally false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoVersesThatComeAsOne
