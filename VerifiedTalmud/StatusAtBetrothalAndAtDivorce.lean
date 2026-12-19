import VerifiedTalmud.Catalog
/-! 113b:3. Rav Ashi’s dilemma concerns the reasoning attributed to Rabbi Elazar. Track assumed competence at each event as hypothetical independent facts, without making a diagnosis or a claim about any group. The passage leaves the dilemma open. The stable possibility excludes the adverse sequence. Allowing change also admits harmless sequences, so possibility alone does not establish what happened. -/
namespace Talmud.StatusAtBetrothalAndAtDivorce
open Catalog

def words : List String := ["ואי", "אמרת", "עתים", "חלים", "ועתים", "שוטה", "קדושי", "מצי", "מקדש", "גרושי", "לא", "מצי", "מגרש", "מאי", "תיקו:"]

def context113ap18 : List String := ["בעא", "רב", "אשי", "מ\"ט", "דר'", "אלעזר", "מיפשט", "פשיטא", "לי'", "דחרש", "דעתא", "קלישתא", "הוא", "ומיהו", "מספקא", "לי'", "אי", "דעתא", "צילותא"]
def context113bp2 : List String := ["למאי", "נפקא", "מינה", "להוציא", "אשתו", "בגט", "אי", "אמרת", "חדא", "דעתא", "הוא", "כקדושין", "כך", "גירושין"]
def risk (atFirst atSecond : Bool) := atFirst && !atSecond
def possible (stable first second : Bool) := !stable || first == second

theorem textualCase (same : Bool) :
    ((words.drop 2).take 4 = ["עתים", "חלים", "ועתים", "שוטה"] ∧
     (words.drop 6).take 7 = ["קדושי", "מצי", "מקדש", "גרושי", "לא", "מצי", "מגרש"]) ∧
    (((context113ap18.drop 0).take 6 = ["בעא", "רב", "אשי", "מ\"ט", "דר'", "אלעזר"] ∧ (context113bp2.drop 6).take 8 = ["אי", "אמרת", "חדא", "דעתא", "הוא", "כקדושין", "כך", "גירושין"]) ∧ ((possible same true false && risk true false) = true ↔ same = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 13).take 2 = ["מאי", "תיקו:"]) ∧
    (((context113ap18.drop 0).take 6 = ["בעא", "רב", "אשי", "מ\"ט", "דר'", "אלעזר"] ∧ (context113bp2.drop 6).take 8 = ["אי", "אמרת", "חדא", "דעתא", "הוא", "כקדושין", "כך", "גירושין"]) ∧ ((possible true a b = true → risk a b = false) ∧ possible false a b = true ∧ risk true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StatusAtBetrothalAndAtDivorce
