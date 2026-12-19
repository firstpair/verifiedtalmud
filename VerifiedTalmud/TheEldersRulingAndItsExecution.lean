import VerifiedTalmud.Catalog
/-! 88b:10–13. For the rebellious elder hold fixed the other conditions of liability. Mere teaching does not cross the implementation threshold. Prior liability for the underlying offense is a separate question. Assume the new route is established. Compare what would have blocked the earlier route, either missing warning when required, or an accepted explanation even in a case requiring no warning. This is a model of the historical discussion. -/
namespace Talmud.TheEldersRulingAndItsExecution
open Catalog

def paragraph10 : List String := ["חזר", "לעירו", "ושנה:", "ת\"ר", "אינו", "חייב", "עד", "שיעשה", "כהוראתו", "או", "שיורה", "לאחרים", "ויעשו", "כהוראתו"]
def paragraph11 : List String := ["בשלמא", "יורה", "לאחרים", "ויעשו", "כהוראתו", "מעיקרא", "לאו", "בר", "קטלא", "הוא", "והשתא", "בר", "קטלא", "הוא", "אלא", "שיעשה", "כהוראתו", "מעיקרא", "נמי", "בר", "קטלא", "הוא", "התינח", "היכא", "דאורי", "בחלב", "ודם", "דמעיקרא", "לאו", "בר", "קטלא", "הוא", "והשתא", "בר", "קטלא", "הוא", "אלא", "היכא", "דאורי", "בחייבי", "מיתות", "ב\"ד", "מעיקרא", "נמי", "בר", "קטלא", "הוא"]
def paragraph12 : List String := ["מעיקרא", "בעי", "התראה", "השתא", "לא", "בעי", "התראה"]
def paragraph13 : List String := ["מסית", "דלא", "בעי", "התראה", "מאי", "איכא", "למימר", "מעיקרא", "אי", "אמר", "טעמא", "מקבלינן", "מיניה", "השתא", "אי", "אמר", "טעמא", "לא", "מקבלינן", "מיניה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def implemented (self instruct followed : Bool) := self || (instruct && followed)
def before (capital warningRequired warned excuse : Bool) :=
  capital && (!warningRequired || warned) && !excuse

theorem textualCase (did follow : Bool) :
    ((words.drop 4).take 10 = ["אינו", "חייב", "עד", "שיעשה", "כהוראתו", "או", "שיורה", "לאחרים", "ויעשו", "כהוראתו"] ∧
     (words.drop 28).take 8 = ["אלא", "שיעשה", "כהוראתו", "מעיקרא", "נמי", "בר", "קטלא", "הוא"] ∧
     (words.drop 50).take 6 = ["אלא", "היכא", "דאורי", "בחייבי", "מיתות", "ב\"ד"]) ∧
    (implemented did true follow ≠ implemented did false follow ↔ did = false ∧ follow = true) := by
  refine ⟨by decide, ?_⟩
  cases did <;> cases follow <;> decide

theorem consequence (warned excuse : Bool) :
    ((words.drop 61).take 7 = ["מעיקרא", "בעי", "התראה", "השתא", "לא", "בעי", "התראה"] ∧
     (words.drop 68).take 4 = ["מסית", "דלא", "בעי", "התראה"] ∧
     (words.drop 75).take 6 = ["מעיקרא", "אי", "אמר", "טעמא", "מקבלינן", "מיניה"] ∧
     (words.drop 81).take 7 = ["השתא", "אי", "אמר", "טעמא", "לא", "מקבלינן", "מיניה:"]) ∧
    ((before true true warned false = false ↔ warned = false) ∧ (before true false warned excuse = false ↔ excuse = true)) := by
  refine ⟨by decide, ?_⟩
  cases warned <;> cases excuse <;> decide

end Talmud.TheEldersRulingAndItsExecution
