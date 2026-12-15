import VerifiedTalmud.Catalog
/-! 20b:1–4. Use just the five duties named in the opening and its explanation. The flags represent the proposed effect of accepting divine kingship and of the analogy to mezuzah. -/
namespace Talmud.TwoSuggestedExceptionsToTimeBoundExemption
open Catalog

def paragraph1 : List String := ["ומן", "התפלין", "וחייבין", "בתפלה", "ובמזוזה", "ובברכת", "המזון:"]
def paragraph2 : List String := ["גמ׳", "ק\"ש", "פשיטא", "מצות", "עשה", "שהזמן", "גרמא", "הוא", "וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]
def paragraph3 : List String := ["מהו", "דתימא", "הואיל", "ואית", "בה", "מלכות", "שמים", "קמ\"ל:"]
def paragraph4 : List String := ["ומן", "התפלין:", "פשיטא", "מהו", "דתימא", "הואיל", "ואתקש", "למזוזה", "קמ\"ל:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
inductive Duty where | shema | tefillin | prayer | mezuzah | grace deriving DecidableEq
abbrev obligated (d : Duty) := d ∈ [Duty.prayer,.mezuzah,.grace]
abbrev revised (k link : Bool) (d : Duty) := obligated d ∨ (d = .shema ∧ k = true) ∨ (d = .tefillin ∧ link = true)

theorem textualCase (d : Duty) :
    ((words.drop 2).take 5 = ["וחייבין", "בתפלה", "ובמזוזה", "ובברכת", "המזון:"] ∧
     (words.drop 16).take 6 = ["מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"] ∧
     (words.drop 30).take 2 = ["ומן", "התפלין:"]) ∧
    (¬ obligated d ↔ d = .shema ∨ d = .tefillin) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k l : Bool) :
    ((words.drop 24).take 6 = ["הואיל", "ואית", "בה", "מלכות", "שמים", "קמ\"ל:"] ∧
     (words.drop 35).take 4 = ["הואיל", "ואתקש", "למזוזה", "קמ\"ל:"]) ∧
    (¬ revised k l .shema ∧ ¬ revised k l .tefillin ↔ k = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases l <;> decide

end Talmud.TwoSuggestedExceptionsToTimeBoundExemption
