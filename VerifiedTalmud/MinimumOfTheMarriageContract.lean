import VerifiedTalmud.Catalog
/-! 51a:8–11. A virgin collects two hundred dinars and a widow one hundred, as a stipulation of the court. He holds that writing less than these sums makes the relationship licentious, so the minimum must stand even without a document. -/
namespace Talmud.MinimumOfTheMarriageContract
open Catalog

def paragraph8 : List String := ["מתני׳", "לא", "כתב", "לה", "כתובה", "בתולה", "גובה", "מאתים", "ואלמנה", "מנה", "מפני", "שהוא", "תנאי", "בית", "דין", "כתב", "לה", "שדה", "שוה", "מנה", "תחת", "מאתים", "זוז", "ולא", "כתב", "לה", "כל", "נכסים", "דאית", "לי", "אחראין", "לכתובתיך", "חייב", "שהוא", "תנאי", "בית", "דין"]
def paragraph9 : List String := ["לא", "כתב", "לה", "אם", "תשתבאי", "אפרקינך", "ואותבינך", "לי", "לאינתו", "ובכהנת", "אהדרינך", "למדינתך", "חייב", "שהוא", "תנאי", "בית", "דין"]
def paragraph10 : List String := ["נשבית", "חייב", "לפדותה", "ואם", "אמר", "הרי", "גיטה", "וכתובתה", "ותפדה", "את", "עצמה", "אינו", "רשאי", "לקתה", "חייב", "לרפאותה", "אמר", "הרי", "גיטה", "וכתובתה", "תרפא", "את", "עצמה", "רשאי:"]
def paragraph11 : List String := ["גמ׳", "מני", "רבי", "מאיר", "היא", "דאמר", "כל", "הפוחת", "לבתולה", "ממאתים", "ולאלמנה", "ממנה", "הרי", "זו", "בעילת", "זנות"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev minimum (virgin : Bool) : Nat := if virgin then 200 else 100
abbrev lawful (virgin : Bool) (written : Nat) : Bool := decide (minimum virgin ≤ written)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 80).take 4 = ["רבי", "מאיר", "היא", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 5 = ["בתולה", "גובה", "מאתים", "ואלמנה", "מנה"]) ∧
    (minimum true = 200 ∧ minimum false = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 84).take 10 = ["כל", "הפוחת", "לבתולה", "ממאתים", "ולאלמנה", "ממנה", "הרי", "זו", "בעילת", "זנות"]) ∧
    (lawful true 100 = false ∧ lawful false 100 = true ∧ lawful true 200 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinimumOfTheMarriageContract
