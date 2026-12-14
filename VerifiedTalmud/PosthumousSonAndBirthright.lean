import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 142b:3–4. With n ordinary sons and one firstborn taking a double share, the estate has n + 2 shares. A true flag marks a son born in his father’s lifetime, following the verse cited in Rava’s name. -/
namespace Talmud.PosthumousSonAndBirthright
open Catalog

def paragraph3 : List String := ["מר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "אמר", "לומר", "שממעט", "בחלק", "בכורה", "ודוקא", "בן", "יום", "אחד", "אבל", "עובר", "לא", "מאי", "טעמא", "(דברים", "כא,", "טו)", "וילדו", "לו", "אמר", "רחמנא"]
def paragraph4 : List String := ["דאמר", "מר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "בן", "שנולד", "לאחר", "מיתת", "אביו", "אינו", "ממעט", "בחלק", "בכורה", "מאי", "טעמא", "וילדו", "לו", "אמר", "רחמנא", "והא", "ליכא"]

def words : List String := paragraph3 ++ paragraph4
abbrev reduces (bornInLifetime : Bool) := bornInLifetime

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-yosef» then decide ((words.drop 0).take 4 = ["מר", "בריה", "דרב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (shares n : Nat) :
    (inPassage «mar-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["לומר", "שממעט", "בחלק", "בכורה"]) ∧
    (shares = n + 2 → (n + 1) + 2 = shares + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «mar-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 9 = ["בן", "שנולד", "לאחר", "מיתת", "אביו", "אינו", "ממעט", "בחלק", "בכורה"]) ∧
    (reduces b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PosthumousSonAndBirthright
