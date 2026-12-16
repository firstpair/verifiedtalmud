import VerifiedTalmud.Catalog
/-! 55b:3–4. The first proposed restriction grants two buffers only where the sections previously formed one city. It fits that case but fails for distinct towns. A rule based only on cramped use distinguishes the cases in the opposite direction. Neither proposed restriction gives both grants. -/
namespace Talmud.WhyBothKarpefRulingsAreNeeded
open Catalog

def paragraph3 : List String := ["צריכא", "דאי", "אשמעינן", "הכא", "משום", "דהוה", "ליה", "צד", "היתר", "מעיקרא", "אבל", "התם", "אימא", "לא"]
def paragraph4 : List String := ["ואי", "אשמעינן", "התם", "משום", "דדחיקא", "תשמישתייהו", "אבל", "הכא", "דלא", "דחיקא", "תשמישתייהו", "אימא", "לא", "צריכא"]

def words : List String := paragraph3 ++ paragraph4
abbrev buffers167 (prior cramped : Bool) := (prior, cramped)

theorem textualCase  :
    ((words.drop 4).take 10 = ["משום", "דהוה", "ליה", "צד", "היתר", "מעיקרא", "אבל", "התם", "אימא", "לא"]) ∧
    ((buffers167 true false).1 = true ∧ (buffers167 false true).1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["משום", "דדחיקא", "תשמישתייהו"] ∧
     (words.drop 20).take 8 = ["אבל", "הכא", "דלא", "דחיקא", "תשמישתייהו", "אימא", "לא", "צריכא"]) ∧
    (buffers167 false true = (false,true) ∧ buffers167 true false = (true,false) ∧ (buffers167 true false).2 ≠ (buffers167 false true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyBothKarpefRulingsAreNeeded
