import VerifiedTalmud.Catalog
/-! 43a:6–7. The identification question concerns a negative commandment. Treat the two proposed extensions as independent. Require the warning for ordinary grain leaven in a mixture and hardened leaven by itself. No author is selected by the question alone. -/
namespace Talmud.TwoFormsOfLeavenInTheQuestion
open Catalog

def paragraph6 : List String := ["הרי", "אלו", "באזהרה:"]
def paragraph7 : List String := ["מאן", "תנא", "דחמץ", "דגן", "גמור", "ע\"י", "תערובות", "ונוקשה", "בעיניה", "בלאו"]

def words : List String := paragraph6 ++ paragraph7
inductive CaseKind where | grainMixture | hardenedAlone deriving DecidableEq
open CaseKind
abbrev covers (mixture hardened : Bool) : CaseKind → Bool | grainMixture => mixture | hardenedAlone => hardened

theorem textualCase (h : Bool) :
    ((words.drop 0).take 3 = ["הרי", "אלו", "באזהרה:"] ∧
     (words.drop 3).take 7 = ["מאן", "תנא", "דחמץ", "דגן", "גמור", "ע\"י", "תערובות"]) ∧
    (covers false h grainMixture = false ∧ covers false h hardenedAlone = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m h : Bool) :
    ((words.drop 10).take 3 = ["ונוקשה", "בעיניה", "בלאו"]) ∧
    ((covers m h grainMixture = true ∧ covers m h hardenedAlone = true) ↔ m = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

end Talmud.TwoFormsOfLeavenInTheQuestion
