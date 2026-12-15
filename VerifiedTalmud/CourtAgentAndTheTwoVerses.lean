import VerifiedTalmud.Catalog
/-! 113b:1–2. Under the initial answer the court agent shares the creditor’s restriction. In the proof’s two-candidate reading, give the creditor priority unless already covered by the entry prohibition. -/
namespace Talmud.CourtAgentAndTheTwoVerses
open Catalog

def paragraph1 : List String := ["לא", "שליח", "ב\"ד", "כמלוה"]
def paragraph2 : List String := ["ת\"ש", "(שמות", "כב,", "כה)", "אם", "חבל", "תחבל", "שלמת", "רעך", "בשליח", "בית", "דין", "הכתוב", "מדבר", "אתה", "אומר", "בשליח", "בית", "דין", "הכתוב", "מדבר", "או", "אינו", "אלא", "בבעל", "חוב", "כשהוא", "אומר", "(דברים", "כד,", "י)", "לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו", "הרי", "בע\"ח", "אמור", "הא", "מה", "אני", "מקיים", "אם", "חבל", "תחבל", "שלמת", "רעך", "בשליח", "ב\"ד", "הכתוב", "מדבר"]

def words : List String := paragraph1 ++ paragraph2
inductive Actor where | agent | creditor deriving DecidableEq
open Actor
abbrev waits (likeCreditor : Bool) (a : Actor) := a = creditor ∨ likeCreditor = true
abbrev assigned (creditorCovered : Bool) := if creditorCovered then agent else creditor

theorem textualCase (a : Actor) :
    ((words.drop 1).take 3 = ["שליח", "ב\"ד", "כמלוה"]) ∧
    (waits true a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    ((words.drop 35).take 6 = ["לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו"] ∧
     (words.drop 41).take 3 = ["הרי", "בע\"ח", "אמור"] ∧
     (words.drop 53).take 4 = ["בשליח", "ב\"ד", "הכתוב", "מדבר"]) ∧
    (assigned c = agent ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CourtAgentAndTheTwoVerses
