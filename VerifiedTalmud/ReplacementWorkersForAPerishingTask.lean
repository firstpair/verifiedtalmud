import VerifiedTalmud.Catalog
/-! 76b:8–9. He may say: I fixed one sela for you, come and take two, and later pay only the one. The first flag marks that the matter involves loss, the second that other workers are available. If other workers are available he has only a grievance. -/
namespace Talmud.ReplacementWorkersForAPerishingTask
open Catalog

def paragraph8 : List String := ["במה", "דברים", "אמורים", "בדבר", "שאין", "אבוד", "אבל", "בדבר", "האבוד", "שוכר", "עליהן", "או", "מטען", "כיצד", "מטען", "אומר", "להן", "סלע", "קצצתי", "לכם", "באו", "וטלו", "שתים", "ועד", "כמה", "שוכר", "עליהן", "עד", "ארבעים", "וחמשים", "זוז"]
def paragraph9 : List String := ["במה", "דברים", "אמורים", "בזמן", "שאין", "שם", "פועלים", "לשכור", "אבל", "יש", "שם", "פועלים", "לשכור", "ואמר", "צא", "ושכור", "מאלו", "אין", "לו", "עליהן", "אלא", "תרעומת"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayHireAtTheirExpense (lossImminent workersAvailable : Bool) : Bool := lossImminent && !workersAvailable
abbrev promisedDouble (sela : Nat) : Nat := 2 * sela

theorem textualCase (s : Nat) :
    ((words.drop 13).take 10 = ["כיצד", "מטען", "אומר", "להן", "סלע", "קצצתי", "לכם", "באו", "וטלו", "שתים"]) ∧
    (s = 1 → promisedDouble s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold promisedDouble
  omega

theorem consequence (l : Bool) :
    ((words.drop 39).take 14 = ["אבל", "יש", "שם", "פועלים", "לשכור", "ואמר", "צא", "ושכור", "מאלו", "אין", "לו", "עליהן", "אלא", "תרעומת"]) ∧
    (mayHireAtTheirExpense l true = false ∧ (mayHireAtTheirExpense l false = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ReplacementWorkersForAPerishingTask
