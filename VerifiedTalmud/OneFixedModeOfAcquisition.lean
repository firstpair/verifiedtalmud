import VerifiedTalmud.Catalog
/-! 13a:24–26. The argument requires at least one sufficient act by itself for the goods. It rules out impossibility and requiring two acts but leaves a choice of routes open. Require exactly one sufficient route, as for a fellow Jew, and exclude the pulling route by Abaye’s contrast. The proposal allowing either act then fails. -/
namespace Talmud.OneFixedModeOfAcquisition
open Catalog

def paragraph24 : List String := ["ואימא", "לעובד", "כוכבים", "כלל", "כלל", "לא", "אמרי", "לאו", "ק\"ו", "הוא", "אם", "גופו", "קנה", "ממונו", "לא", "כ\"ש"]
def paragraph25 : List String := ["אימא", "לעובד", "כוכבים", "עד", "דאיכא", "תרתי", "לאו", "ק\"ו", "הוא", "גופו", "באחד", "ממונו", "בשתים"]
def paragraph26 : List String := ["ואימא", "או", "בהא", "או", "בהא", "דומיא", "דעמיתך"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
def context13ap23 : List String := ["ישראל", "מישראל", "יוכיחו", "דגופו", "קני", "בכסף", "ממונו", "במשיכה", "אלא", "אמר", "אביי", "בדיניהם", "שפסקה", "להם", "תורה", "(ויקרא", "כה,", "יד)", "וכי", "תמכרו", "ממכר", "לעמיתך", "לעמיתך", "במשיכה", "הא", "לעובד", "כוכבים", "בכסף"]
def context13bp1 : List String := ["מה", "עמיתך", "באחת", "אף", "עובד", "כוכבים", "נמי", "באחת"]
inductive Method where
  | none | payment | pulling | both | either
  deriving DecidableEq
def buys (m : Method) (paid pulled : Bool) := match m with
  | .none => false
  | .payment => paid
  | .pulling => pulled
  | .both => paid && pulled
  | .either => paid || pulled
def single (m : Method) := buys m true false || buys m false true
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context13ap23.drop 9).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (m : Method) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 5 = ["לעובד", "כוכבים", "כלל", "כלל", "לא"] ∧
     (words.drop 10).take 6 = ["אם", "גופו", "קנה", "ממונו", "לא", "כ\"ש"] ∧
     (words.drop 19).take 3 = ["עד", "דאיכא", "תרתי"] ∧
     (words.drop 25).take 4 = ["גופו", "באחד", "ממונו", "בשתים"]) ∧
    (single m = false ↔ m = .none ∨ m = .both) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Method) :
    (inPassage «abaye» = true ∧
     (words.drop 29).take 7 = ["ואימא", "או", "בהא", "או", "בהא", "דומיא", "דעמיתך"]) ∧
    (((context13ap23.drop 22).take 6 = ["לעמיתך", "במשיכה", "הא", "לעובד", "כוכבים", "בכסף"] ∧ (context13bp1.drop 0).take 8 = ["מה", "עמיתך", "באחת", "אף", "עובד", "כוכבים", "נמי", "באחת"]) ∧ ((single m = true ∧ buys m false true = false) ↔ m = .payment)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OneFixedModeOfAcquisition
