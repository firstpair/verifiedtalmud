import VerifiedTalmud.Catalog
/-! 42a:1–2. Assume a participant acting for the group. Compare general agency with the narrower rule restricted to a person sharing in the offering. The objection identifies a feature of the example that might limit the inference to partners. -/
namespace Talmud.OneParticipantAndTheWholeAssembly
open Catalog

def paragraph1 : List String := ["בפסח", "אחד", "שנא'", "(שמות", "יב,", "ו)", "ושחטו", "אותו", "כל", "קהל", "עדת", "ישראל", "בין", "הערבים", "וכי", "כל", "הקהל", "כולם", "שוחטים", "והלא", "אינו", "שוחט", "אלא", "אחד", "אלא", "מכאן", "שכל", "ישראל", "יוצאים", "בפסח", "אחד", "שליח", "בקדשים", "מנא", "ליה"]
def paragraph2 : List String := ["מיניה", "ודילמא", "שאני", "התם", "דאית", "ליה", "שותפות", "בגוייהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev represented (general partner : Bool) := general || partner

theorem textualCase  :
    ((words.drop 14).take 10 = ["וכי", "כל", "הקהל", "כולם", "שוחטים", "והלא", "אינו", "שוחט", "אלא", "אחד"] ∧
     (words.drop 24).take 7 = ["אלא", "מכאן", "שכל", "ישראל", "יוצאים", "בפסח", "אחד"]) ∧
    (represented true true = true ∧ represented false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 31).take 4 = ["שליח", "בקדשים", "מנא", "ליה"] ∧
     (words.drop 36).take 7 = ["ודילמא", "שאני", "התם", "דאית", "ליה", "שותפות", "בגוייהו"]) ∧
    (represented true p ≠ represented false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneParticipantAndTheWholeAssembly
