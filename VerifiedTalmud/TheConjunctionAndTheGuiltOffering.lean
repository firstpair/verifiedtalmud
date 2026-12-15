import VerifiedTalmud.Catalog
/-! 65b:7–11. Record the additional fifth first and the guilt offering second. Hold the other conditions fixed and vary whether the monetary payment is principal alone. The separation marks different recipients. In the joined reading both obligations still depend on the same monetary condition. -/
namespace Talmud.TheConjunctionAndTheGuiltOffering
open Catalog

def paragraph7 : List String := ["אמר", "מר", "וחכמים", "אומרים", "בראשו", "וחמישיתו", "ממון", "המשתלם", "בראש", "מוסיף", "חומש", "ממון", "שאין", "משתלם", "בראש", "אין", "מוסיף", "חומש", "אבל", "אשם", "מייתי"]
def paragraph8 : List String := ["מאי", "שנא", "חומש", "דלא", "משלם", "דכתיב", "בראשו", "וחמישיתו", "אשם", "נמי", "לא", "משלם", "דהא", "כתיב", "בראשו", "וחמישיתו", "ואת", "אשמו"]
def paragraph9 : List String := ["אמרי", "לך", "רבנן", "את", "פסקיה", "קרא"]
def paragraph10 : List String := ["ור\"ש", "בן", "יוחאי", "ואת", "ערביה", "קרא", "ורבנן", "אמרי", "לך", "לא", "ליכתוב", "רחמנא", "לא", "וי\"ו", "ולא", "את"]
def paragraph11 : List String := ["ור\"ש", "בן", "יוחאי", "אמר", "לך", "את", "לא", "סגיא", "דלא", "כתב", "לאפסוקי", "בין", "ממון", "גבוה", "לממון", "הדיוט", "הלכך", "אתא", "וי\"ו", "ערביה", "קרא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev obligations (join principalOnly : Bool) := (principalOnly, !join || principalOnly)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 45).take 3 = ["ור\"ש", "בן", "יוחאי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 10 = ["ממון", "שאין", "משתלם", "בראש", "אין", "מוסיף", "חומש", "אבל", "אשם", "מייתי"] ∧
     (words.drop 42).take 3 = ["את", "פסקיה", "קרא"]) ∧
    (obligations false p = (p,true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 3 = ["ואת", "ערביה", "קרא"] ∧
     (words.drop 71).take 11 = ["לאפסוקי", "בין", "ממון", "גבוה", "לממון", "הדיוט", "הלכך", "אתא", "וי\"ו", "ערביה", "קרא"]) ∧
    (obligations true p ≠ obligations false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheConjunctionAndTheGuiltOffering
