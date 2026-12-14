import VerifiedTalmud.Catalog
/-! 28a:6–9. Count one for the first word and two for each plural word, as the paragraph does. Take fifty, fifty-two and sixty as ages in years. -/
namespace Talmud.DaysAndYearsOfDeath
open Catalog

def paragraph6 : List String := ["שני", "ימים", "ומת", "זו", "היא", "מיתה", "דחויה", "ג'", "גערה", "ארבעה", "נזיפה", "חמשה", "זו", "היא", "מיתת", "כל", "אדם"]
def paragraph7 : List String := ["א\"ר", "חנין", "מאי", "קרא", "(דברים", "לא,", "יד)", "הן", "קרבו", "ימיך", "למות", "הן", "חד", "קרבו", "תרי", "ימיך", "תרי", "הא", "חמשה", "הן", "חד", "שכן", "בלשון", "יוני", "קורין", "לאחת", "הן"]
def paragraph8 : List String := ["מת", "בחמשים", "שנה", "זו", "היא", "מיתת", "כרת", "חמשים", "ושתים", "שנה", "זו", "היא", "מיתתו", "של", "שמואל", "הרמתי", "ששים", "זו", "היא", "מיתה", "בידי", "שמים"]
def paragraph9 : List String := ["אמר", "מר", "זוטרא", "מאי", "קרא", "דכתיב", "(איוב", "ה,", "כו)", "תבא", "בכלח", "אלי", "קבר", "בכלח", "בגימטריא", "שיתין", "הוו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 58).take 2 = ["שמואל", "הרמתי"]) else
  if p = «mar-zutra» then decide ((words.drop 67).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 28).take 8 = ["הן", "חד", "קרבו", "תרי", "ימיך", "תרי", "הא", "חמשה"]) ∧
    (a = 1 → b = 2 → c = 2 → a + b + c = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k s h : Nat) :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 51).take 9 = ["חמשים", "ושתים", "שנה", "זו", "היא", "מיתתו", "של", "שמואל", "הרמתי"] ∧
     (words.drop 60).take 6 = ["ששים", "זו", "היא", "מיתה", "בידי", "שמים"]) ∧
    (k = 50 → s = 52 → h = 60 → k < s ∧ s < h ∧ h - s = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DaysAndYearsOfDeath
