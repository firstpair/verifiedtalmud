import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11b:2–4. One letter went to the Upper and Lower Galilee, one to the Upper and Lower South, one to the Diaspora. Rabban Gamliel is not linked: the Gemara’s remark that this followed his deposition points to Rabban Gamliel of Yavneh, while the Temple Mount setting suggests the Elder. The letter to the Diaspora says the fledglings are tender, the lambs thin, and the spring has not come. The flags mark the arrival of spring and grown lambs. -/
namespace Talmud.ThreeLettersOfIntercalation
open Catalog

def paragraph2 : List String := ["דתניא", "מעשה", "ברבן", "גמליאל", "שהיה", "יושב", "על", "גב", "מעלה", "בהר", "הבית", "והיה", "יוחנן", "סופר", "הלז", "עומד", "לפניו", "ושלש", "איגרות", "חתוכות", "לפניו", "מונחות"]
def paragraph3 : List String := ["אמר", "לו", "טול", "איגרתא", "חדא", "וכתוב", "לאחנא", "בני", "גלילאה", "עילאה", "ולאחנא", "בני", "גלילאה", "תתאה", "שלומכון", "יסגא", "מהודעין", "אנחנא", "לכון", "דזמן", "ביעורא", "מטא", "לאפרושי", "מעשרא", "ממעטנא", "דזיתא", "וטול", "איגרתא", "חדא", "וכתוב", "לאחנא", "בני", "דרומא", "שלומכון", "יסגא", "מהודעין", "אנחנא", "לכון", "דזמן", "ביעורא", "מטא", "לאפרושי", "מעשרא", "מעומרי", "שיבליא"]
def paragraph4 : List String := ["וטול", "איגרתא", "חדא", "וכתוב", "לאחנא", "בני", "גלוותא", "בבבל", "ולאחנא", "דבמדי", "ולשאר", "כל", "גלוותא", "דישראל", "שלומכון", "יסגא", "לעלם", "מהודעין", "אנחנא", "לכון", "דגוזליא", "רכיכין", "ואימריא", "ערקין", "וזמנא", "דאביבא", "לא", "מטא", "ושפרא", "מילתא", "באנפאי", "ובאנפי", "חביריי", "ואוסיפית", "על", "שתא", "דא", "יומין", "תלתין", "דילמא", "בתר", "דעברוהו:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev letters (galilee south diaspora : Nat) : Nat := galilee + south + diaspora
abbrev intercalate (springArrived lambsGrown : Bool) := !springArrived || !lambsGrown

def inPassage (p : Person) : Bool :=
  if p = «yohanan-the-scribe» then decide ((words.drop 12).take 2 = ["יוחנן", "סופר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «yohanan-the-scribe» = true ∧
     (words.drop 17).take 5 = ["ושלש", "איגרות", "חתוכות", "לפניו", "מונחות"]) ∧
    (letters 1 1 1 = 3 ∧ letters n 1 1 = n + 2) := by
  refine ⟨by decide, ?_⟩
  unfold letters
  omega

theorem consequence (l : Bool) :
    (inPassage «yohanan-the-scribe» = true ∧
     (words.drop 91).take 4 = ["וזמנא", "דאביבא", "לא", "מטא"]) ∧
    (intercalate false l = true ∧ intercalate true true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThreeLettersOfIntercalation
