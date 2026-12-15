import VerifiedTalmud.Catalog
/-! 6b:3–4. Fix witnesses who testify after consecration. If evaluation was possible initially, assume valid consecration and subsequent disqualification. Model the proposed retroactive error as conditional on evaluation having been impossible. This is the challenge before any reply. -/
namespace Talmud.WitnessesAfterConsecration
open Catalog

def paragraph3 : List String := ["אלא", "לבתר", "דקדוש", "אי", "אמרת", "בשלמא", "מים", "בודקין", "אותה", "אלמא", "בת", "מקדש", "ומקרב", "היא", "וכי", "קדוש", "מעיקרא", "שפיר", "קדוש", "ומשום", "הכי", "מנחתה", "נשרפת"]
def paragraph4 : List String := ["אלא", "אי", "אמרת", "אין", "המים", "בודקין", "אותה", "תיגלי", "מילתא", "למפרע", "דכי", "קדוש", "מעיקרא", "בטעות", "קדוש", "ותיפוק", "לחולין"]

def words : List String := paragraph3 ++ paragraph4
inductive Fate where | burned | ordinary deriving DecidableEq
abbrev outcome (evaluates : Bool) := if evaluates then Fate.burned else .ordinary

theorem textualCase  :
    ((words.drop 14).take 9 = ["וכי", "קדוש", "מעיקרא", "שפיר", "קדוש", "ומשום", "הכי", "מנחתה", "נשרפת"]) ∧
    (outcome true = .burned) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 36).take 4 = ["בטעות", "קדוש", "ותיפוק", "לחולין"]) ∧
    (outcome e = .ordinary ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WitnessesAfterConsecration
