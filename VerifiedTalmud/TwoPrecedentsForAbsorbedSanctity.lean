import VerifiedTalmud.Catalog
/-! 98a:2–6. Isolate the absorption analogy from the intervening analogies for other rules. Track sanctification through absorption alone. No other grounds are considered. -/
namespace Talmud.TwoPrecedentsForAbsorbedSanctity
open Catalog

def paragraph2 : List String := ["חטאת", "מה", "חטאת", "מתקדשת", "בבלוע", "אף", "כל", "מתקדשת", "בבלוע"]
def paragraph3 : List String := ["אשם", "מה", "אשם", "אין", "שפיר", "ושליא", "קדוש", "בו", "אף", "כל", "אין", "שפיר", "ושליא", "קדוש", "בו", "קסבר", "וולדות", "קדשים", "בהווייתן", "הן", "קדושים", "ודנין", "אפשר", "משאי", "אפשר"]
def paragraph4 : List String := ["מלואים", "מה", "מלואים", "מותריהן", "בשריפה", "ואין", "בעלי", "חיים", "במותריהן", "אף", "כל", "מותריהן", "בשריפה", "ואין", "בעלי", "חיים", "במותריהן"]
def paragraph5 : List String := ["שלמים", "מה", "שלמים", "מפגלין", "ומתפגלין", "אף", "כל", "מפגלין", "ומתפגלין"]
def paragraph6 : List String := ["במתניתא", "תנא", "משמיה", "דר\"ע", "מנחה", "מה", "מנחה", "מתקדשת", "בבלוע", "אף", "כל", "מתקדשת", "בבלוע"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
inductive SourceKind where | sin | meal deriving DecidableEq
open SourceKind
abbrev precedent (akiva : Bool) := if akiva then meal else sin
abbrev extendsRule (k : SourceKind) (absorbed : Bool) := match k with | sin => absorbed | meal => absorbed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 63).take 1 = ["דר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 9 = ["חטאת", "מה", "חטאת", "מתקדשת", "בבלוע", "אף", "כל", "מתקדשת", "בבלוע"] ∧
     (words.drop 60).take 5 = ["במתניתא", "תנא", "משמיה", "דר\"ע", "מנחה"]) ∧
    (precedent false = sin ∧ precedent true = meal ∧ precedent false ≠ precedent true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 65).take 8 = ["מה", "מנחה", "מתקדשת", "בבלוע", "אף", "כל", "מתקדשת", "בבלוע"]) ∧
    (extendsRule (precedent true) a = extendsRule (precedent false) a ∧ extendsRule meal a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoPrecedentsForAbsorbedSanctity
