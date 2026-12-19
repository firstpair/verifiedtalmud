import VerifiedTalmud.Catalog
/-! 91a:1–2. In Rav Pappa’s account of Rava’s question, the answer assigns the consequence of the priestly restriction to the husband. Under the cited formulation coercion preserves the contractual claim even when separation follows. Cross the two statuses of the husband with coercion or its absence as the passage does. Only the priestly case with coercion gives both separation on the stated ground and the marriage-contract payment. -/
namespace Talmud.ThePriestsWifeAndTheEntitlement
open Catalog

def paragraph1 : List String := ["וגברא", "הוא", "דנסתחפה", "שדהו", "ואמרינן", "ליה", "מתני'", "היא", "האומרת", "טמאה", "אני", "לך", "יש", "לה", "כתובה"]
def paragraph2 : List String := ["במאי", "עסקינן", "אילימא", "באשת", "ישראל", "אי", "ברצון", "כלום", "יש", "לה", "כתובה", "ואי", "באונס", "מי", "קא", "מיתסרא", "על", "גברא", "ואלא", "באשת", "כהן", "אי", "ברצון", "כלום", "יש", "לה", "כתובה", "מי", "גרעה", "מאשת", "ישראל", "ברצון", "אלא", "לאו", "באונס", "וקתני", "יש", "לה", "כתובה"]

def words : List String := paragraph1 ++ paragraph2
def context90bp9 : List String := ["אמר", "רב", "פפא", "בדיק", "לן", "רבא", "אשת", "כהן", "שנאנסה", "יש", "לה", "כתובה", "או", "אין", "לה", "כתובה", "כיון", "דאונס", "לגבי", "כהן", "כרצון", "לגבי", "ישראל", "דמי", "אין", "לה", "כתובה", "או", "דילמא", "מצי", "אמרה", "ליה", "אנא", "הא", "חזינא"]
def separation (priest coerced : Bool) := priest || !coerced
def payment (coerced : Bool) := coerced
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context90bp9.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((context90bp9.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["וגברא", "הוא", "דנסתחפה", "שדהו"] ∧
     (words.drop 8).take 7 = ["האומרת", "טמאה", "אני", "לך", "יש", "לה", "כתובה"]) ∧
    (((context90bp9.drop 6).take 10 = ["אשת", "כהן", "שנאנסה", "יש", "לה", "כתובה", "או", "אין", "לה", "כתובה"]) ∧ (separation true c = true ∧ payment c = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p c : Bool) :
    ((words.drop 17).take 3 = ["אילימא", "באשת", "ישראל"] ∧
     (words.drop 26).take 5 = ["ואי", "באונס", "מי", "קא", "מיתסרא"] ∧
     (words.drop 33).take 3 = ["ואלא", "באשת", "כהן"] ∧
     (words.drop 47).take 7 = ["אלא", "לאו", "באונס", "וקתני", "יש", "לה", "כתובה"]) ∧
    (separation p c = true ∧ payment c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.ThePriestsWifeAndTheEntitlement
