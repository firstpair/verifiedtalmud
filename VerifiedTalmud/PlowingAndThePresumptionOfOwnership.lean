import VerifiedTalmud.Catalog
/-! 36b:1–2. The first flag marks a year in which the field was only plowed, the second Rabbi Aḥa’s view. Both sides of that dispute agree plowing does not count. The flags are as before. Rav Ḥisda attributes “some say” to Rabbi Aḥa, who counts plowing toward the presumption. The Tanna Rabbi Aḥa is left unnamed; the catalog’s rav-aha is an Amora. -/
namespace Talmud.PlowingAndThePresumptionOfOwnership
open Catalog

def paragraph1 : List String := ["אפילו", "יום", "אחד", "נמי", "אלא", "דכולי", "עלמא", "ניר", "לא", "הוי", "חזקה", "והכא", "פירא", "רבא", "ופירא", "זוטא", "איכא", "בינייהו"]
def paragraph2 : List String := ["תנו", "רבנן", "ניר", "אינו", "חזקה", "וי\"א", "הרי", "זה", "חזקה", "מאן", "י\"א", "אמר", "רב", "חסדא", "ר'", "אחא", "היא", "דתניא", "נרה", "שנה", "וזרעה", "ב'", "נרה", "ב'", "וזרעה", "שנה", "אינה", "חזקה", "ר'", "אחא", "אומר", "הרי", "זו", "חזקה"]

def words : List String := paragraph1 ++ paragraph2
abbrev establishes (onlyPlowed ahaView : Bool) : Bool := !onlyPlowed || ahaView

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 29).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 6 = ["דכולי", "עלמא", "ניר", "לא", "הוי", "חזקה"]) ∧
    (establishes true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 49).take 3 = ["הרי", "זו", "חזקה"]) ∧
    (establishes true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PlowingAndThePresumptionOfOwnership
