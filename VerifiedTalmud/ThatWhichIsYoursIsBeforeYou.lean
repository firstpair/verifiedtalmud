import VerifiedTalmud.Catalog
/-! 98b:11–12. The first flag marks return of the very object robbed, the second an ox already sentenced. The robber returns the object as it was robbed; returning something else does not discharge him. The list ends with an ox not yet sentenced; once sentenced it is not on the list. -/
namespace Talmud.ThatWhichIsYoursIsBeforeYou
open Catalog

def paragraph11 : List String := ["אשכחיה", "רב", "חסדא", "לרבה", "בר", "שמואל", "א\"ל", "תנית", "מידי", "באיסורי", "הנאה", "אמר", "ליה", "אין", "תנינא", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "מה", "תלמוד", "לומר", "אשר", "גזל", "יחזיר", "כעין", "שגזל"]
def paragraph12 : List String := ["מכאן", "אמרו", "גזל", "מטבע", "ונפסל", "פירות", "והרקיבו", "יין", "והחמיץ", "תרומה", "ונטמאת", "חמץ", "ועבר", "עליו", "הפסח", "בהמה", "ונעבדה", "בה", "עבירה", "ושור", "עד", "שלא", "נגמר", "דינו", "אומר", "לו", "הרי", "שלך", "לפניך"]

def words : List String := paragraph11 ++ paragraph12
abbrev discharged (sameObject oxSentenced : Bool) : Bool := sameObject && !oxSentenced

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 3).take 3 = ["לרבה", "בר", "שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 24).take 5 = ["אשר", "גזל", "יחזיר", "כעין", "שגזל"]) ∧
    (discharged true false = true ∧ discharged false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 48).take 5 = ["ושור", "עד", "שלא", "נגמר", "דינו"]) ∧
    (discharged true false = true ∧ discharged true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThatWhichIsYoursIsBeforeYou
