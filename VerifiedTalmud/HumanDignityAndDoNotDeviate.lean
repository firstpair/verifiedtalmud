import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:1–2. The first flag says the prohibition is the rabbinic one rooted in “you shall not deviate”, the second that it is a Torah prohibition itself. Human dignity overrides the former. Rav bar Sheva explained before Rav Kahana that it refers to the lav of “you shall not deviate”, a rabbinic matter; it does not override a Torah prohibition. Rav Kahana is left unnamed until the catalog splits the namesakes. -/
namespace Talmud.HumanDignityAndDoNotDeviate
open Catalog

def paragraph1 : List String := ["בלאו", "(דברים", "יז,", "יא)", "דלא", "תסור"]
def paragraph2 : List String := ["ואיכא", "דאמרי", "מהתם", "א\"ל", "וא\"ל", "מאי", "דעתיך", "למישדייה", "והאמר", "מר", "גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה", "והא", "תרגומה", "רב", "בר", "שבא", "קמיה", "דרב", "כהנא", "בלאו", "דלא", "תסור", "הכא", "נמי", "כרמלית", "דרבנן", "היא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev dignityOverrides (rabbinicLav torahLav : Bool) : Bool := rabbinicLav && !torahLav

def inPassage (p : Person) : Bool :=
  if p = «rav-bar-sheva» then decide ((words.drop 25).take 4 = ["תרגומה", "רב", "בר", "שבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-bar-sheva» = true ∧
     (words.drop 4).take 2 = ["דלא", "תסור"]) ∧
    (dignityOverrides true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-bar-sheva» = true ∧
     (words.drop 16).take 8 = ["גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה"]) ∧
    (dignityOverrides r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HumanDignityAndDoNotDeviate
