import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.EffectWithoutPermission
/-! 5a:7. Compare the model in which effect requires compliance with the outcome taught for separating an inferior portion. Assume all independent conditions are met. Take the warning of sin to imply that the separation takes effect, as in Rava’s reply. Under this reading the demand for the best can still be violated. -/
namespace Talmud.InferiorProduceAndTheBest
open Catalog

def words : List String := ["והרי", "תורם", "מן", "הרעה", "על", "היפה", "דרחמנא", "אמר", "(במדבר", "יח,", "כט)", "מכל", "חלבו"]
def context5ap9 : List String := ["אמר", "לך", "רבא", "שאני", "התם", "כרבי", "אילעא", "דא\"ר", "אילעא", "מנין", "לתורם", "מן", "הרעה", "על", "היפה", "שתרומתו", "תרומה", "שנאמר", "(במדבר", "יח,", "לב)", "ולא", "תשאו", "עליו", "חטא", "בהרימכם", "את", "חלבו", "ממנו", "אם", "אינו", "קדוש", "נשיאות", "חטא", "למה", "מיכן", "לתורם", "מן", "הרעה", "על", "היפה", "שתרומתו", "תרומה"]
def context5ap8 : List String := ["חלבו", "אין", "גירועין", "לא", "ותנן", "אין", "תורמין", "מן", "הרעה", "על", "היפה", "ואם", "תרם", "תרומתו", "תרומה", "אלמא", "מהני", "תיובתא", "דרבא"]


def wouldStand (best exceptionFound : Bool) := best || exceptionFound

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context5ap9.drop 0).take 3 = ["אמר", "לך", "רבא"]) else
  if p = «rabbi-ilaa» then decide ((context5ap9.drop 5).take 2 = ["כרבי", "אילעא"]) else
  false

theorem challengeToRava (best : Bool) :
    (inPassage «rava» = true ∧
     (context5ap8.drop 11).take 4 = ["ואם", "תרם", "תרומתו", "תרומה"] ∧
     (words.drop 1).take 5 = ["תורם", "מן", "הרעה", "על", "היפה"]) ∧
    (wouldStand best false ≠ true ↔ best = false) := by
  refine ⟨by decide, ?_⟩
  cases best <;> decide

theorem theException (sin effective : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (context5ap9.drop 29).take 6 = ["אם", "אינו", "קדוש", "נשיאות", "חטא", "למה"] ∧
     (words.drop 11).take 2 = ["מכל", "חלבו"]) ∧
    ((sin = true → effective = true) → sin = true → wouldStand false effective = true ∧ EffectWithoutPermission.reading effective false = true) := by
  refine ⟨by decide, ?_⟩
  cases sin <;> cases effective <;> decide

end Talmud.InferiorProduceAndTheBest
