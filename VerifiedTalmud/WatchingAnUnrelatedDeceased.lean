import VerifiedTalmud.Catalog
/-! 18a:4–5. An unrelated watcher is expressly exempt, contradicting the proposed exclusion. In these cases either ground suffices alone. Other grounds for exemption lie outside this model. -/
namespace Talmud.WatchingAnUnrelatedDeceased
open Catalog

def paragraph4 : List String := ["מתו", "אין", "אבל", "משמרו", "לא"]
def paragraph5 : List String := ["והתניא", "המשמר", "את", "המת", "אע\"פ", "שאינו", "מתו", "פטור", "מק\"ש", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה", "משמרו", "אע\"פ", "שאינו", "מתו", "מתו", "אע\"פ", "שאינו", "משמרו"]

def words : List String := paragraph4 ++ paragraph5
abbrev exempt135 (relative watching : Bool) := relative || watching

theorem textualCase  :
    ((words.drop 0).take 5 = ["מתו", "אין", "אבל", "משמרו", "לא"] ∧
     (words.drop 6).take 7 = ["המשמר", "את", "המת", "אע\"פ", "שאינו", "מתו", "פטור"]) ∧
    (exempt135 false true = true ∧ exempt135 false true ≠ false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r w : Bool) :
    ((words.drop 22).take 8 = ["משמרו", "אע\"פ", "שאינו", "מתו", "מתו", "אע\"פ", "שאינו", "משמרו"]) ∧
    (exempt135 r w = false ↔ r = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.WatchingAnUnrelatedDeceased
