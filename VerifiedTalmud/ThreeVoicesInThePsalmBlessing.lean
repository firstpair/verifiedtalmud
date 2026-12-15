import VerifiedTalmud.Catalog
/-! 103a:15–16. Locate the quoted lines after the first change of speaker and before the second. The later transition introduces the heavenly blessing. Record whether each transition has occurred. -/
namespace Talmud.ThreeVoicesInThePsalmBlessing
open Catalog

def paragraph15 : List String := ["עד", "כאן", "ברכו", "אביו", "מכאן", "ואילך", "ברכתו", "אמו", "(תהלים", "צא,", "יא)", "כי", "מלאכיו", "יצוה", "לך", "לשמרך", "בכל", "דרכיך", "על", "כפים", "ישאונך", "וגו'", "על", "שחל", "ופתן", "תדרוך", "וגו'"]
def paragraph16 : List String := ["עד", "כאן", "ברכתו", "אמו", "מכאן", "ואילך", "ברכתו", "שמים"]

def words : List String := paragraph15 ++ paragraph16
inductive Voice where | father | mother | heaven deriving DecidableEq
open Voice
abbrev speaker (afterFirst afterSecond : Bool) := if afterSecond then heaven else if afterFirst then mother else father

theorem textualCase  :
    ((words.drop 0).take 8 = ["עד", "כאן", "ברכו", "אביו", "מכאן", "ואילך", "ברכתו", "אמו"] ∧
     (words.drop 11).take 7 = ["כי", "מלאכיו", "יצוה", "לך", "לשמרך", "בכל", "דרכיך"]) ∧
    (speaker false false = father ∧ speaker true false = mother) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 27).take 8 = ["עד", "כאן", "ברכתו", "אמו", "מכאן", "ואילך", "ברכתו", "שמים"]) ∧
    (speaker a b = mother ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeVoicesInThePsalmBlessing
