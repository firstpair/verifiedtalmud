import VerifiedTalmud.Catalog
/-! 20a:1–3. Track possible grounds in this argument only. The explicit exception permits attending to an unattended corpse. The analogy is limited here to omission. Compare a proposed appeal to dignity alone with the restricted inference. Omission describes the other duty left unperformed. -/
namespace Talmud.AnExplicitBurialExceptionAndAnOmission
open Catalog

def paragraph1 : List String := ["אבל", "מטמא", "הוא", "למת", "מצוה", "אמאי", "לימא", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'"]
def paragraph2 : List String := ["שאני", "התם", "דכתיב", "ולאחותו"]
def paragraph3 : List String := ["וליגמר", "מינה", "שב", "ואל", "תעשה", "שאני:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev supported1929 (explicit dignity omission : Bool) := explicit || (dignity && omission)

theorem textualCase (d o : Bool) :
    ((words.drop 0).take 5 = ["אבל", "מטמא", "הוא", "למת", "מצוה"] ∧
     (words.drop 15).take 4 = ["שאני", "התם", "דכתיב", "ולאחותו"]) ∧
    (supported1929 true d o ≠ supported1929 false d o ↔ d = false ∨ o = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

theorem consequence (e d o : Bool) :
    ((words.drop 19).take 6 = ["וליגמר", "מינה", "שב", "ואל", "תעשה", "שאני:"]) ∧
    (supported1929 e d true ≠ supported1929 e d o ↔ e = false ∧ d = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> cases o <;> decide

end Talmud.AnExplicitBurialExceptionAndAnOmission
