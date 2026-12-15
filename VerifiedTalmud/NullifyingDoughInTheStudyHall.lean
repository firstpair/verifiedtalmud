import VerifiedTalmud.Catalog
/-! 7a:3–5. The first flag marks leaven already leavened, the second that the prohibition has begun; on the Festival the prohibition has begun, so leaven that is already leaven cannot be nullified. A student sitting before his teacher remembers kneaded dough at home that has not yet leavened (first flag false); he nullifies it before it leavens, whatever the time. -/
namespace Talmud.NullifyingDoughInTheStudyHall
open Catalog

def paragraph3 : List String := ["ולבתר", "איסורא", "לא", "מצי", "מבטיל", "ליה", "והא", "תניא", "היה", "יושב", "בבית", "המדרש", "ונזכר", "שיש", "חמץ", "בתוך", "ביתו", "מבטלו", "בלבו", "אחד", "שבת", "ואחד", "יום", "טוב", "בשלמא", "שבת", "משכחת", "לה", "כגון", "שחל", "ארבעה", "עשר", "להיות", "בשבת", "אלא", "יום", "טוב", "בתר", "איסורא", "הוא"]
def paragraph4 : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "הכא", "בתלמיד", "יושב", "לפני", "רבו", "עסקינן", "ונזכר", "שיש", "עיסה", "מגולגלת", "בתוך", "ביתו", "ומתיירא", "שמא", "תחמיץ", "קדים", "ומבטיל", "ליה", "מיקמי", "דתחמיץ"]
def paragraph5 : List String := ["דיקא", "נמי", "דקתני", "היה", "יושב", "בתוך", "בית", "המדרש", "שמע", "מינה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayNullify (alreadyLeavened prohibitionBegun : Bool) := !alreadyLeavened || !prohibitionBegun

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 40).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 19).take 5 = ["אחד", "שבת", "ואחד", "יום", "טוב"]) ∧
    (mayNullify true true = false ∧ mayNullify l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 51).take 6 = ["ונזכר", "שיש", "עיסה", "מגולגלת", "בתוך", "ביתו"]) ∧
    (mayNullify false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NullifyingDoughInTheStudyHall
