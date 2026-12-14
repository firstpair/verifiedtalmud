import VerifiedTalmud.Catalog
/-! 23a:15. The first flag says they lie in the public domain, the second that they lie as if fallen rather than placed, the third that they bear a distinguishing mark. Without a mark, in the public domain they belong to the finder; in a private domain only if they fell. With a distinguishing mark he must announce it everywhere, fallen or placed. -/
namespace Talmud.SheavesSignAnnouncedZevid
open Catalog

def words : List String := ["ואמר", "רב", "זביד", "משמיה", "דרבא", "הלכתא", "כריכות", "ברשות", "הרבים", "הרי", "אלו", "שלו", "ברשות", "היחיד", "אי", "דרך", "נפילה", "הרי", "אלו", "שלו", "אי", "דרך", "הנחה", "נוטל", "ומכריז", "וזה", "וזה", "בדבר", "שאין", "בו", "סימן", "אבל", "בדבר", "שיש", "בו", "סימן", "לא", "שנא", "ברה\"ר", "ולא", "שנא", "ברשות", "היחיד", "בין", "דרך", "נפילה", "ובין", "דרך", "הנחה", "חייב", "להכריז"]

abbrev keepsFind (publicDomain fallen hasSign : Bool) : Bool := !hasSign && (publicDomain || fallen)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 4 = ["ואמר", "רב", "זביד", "משמיה"]) else
  if p = «rava» then decide ((words.drop 3).take 3 = ["משמיה", "דרבא", "הלכתא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["כריכות", "ברשות", "הרבים", "הרי", "אלו", "שלו"]) ∧
    (keepsFind true f false = true ∧ keepsFind false true false = true ∧ keepsFind false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p f : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 8 = ["בין", "דרך", "נפילה", "ובין", "דרך", "הנחה", "חייב", "להכריז"]) ∧
    (keepsFind p f true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.SheavesSignAnnouncedZevid
