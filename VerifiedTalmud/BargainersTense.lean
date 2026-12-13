import VerifiedTalmud.Catalog
/-! 21a:3. TEXT The question and its answer repeat the subject, changing the tense of the predicate. -/
namespace Talmud.BargainersTense
open Catalog

def text : List String := ["רבא", "אמר", "אפילו", "תימא", "רבנן", "מי", "קתני", "שניהן", "רצו", "שניהן", "רוצין", "קתני"]

def reads (p : Person) (i : Nat) := p = «rava» ∧ text[i]? = some "שניהן" ∧ text[i+1]? = some "רוצין"

theorem contrast : reads «rava» 9 ∧ ¬reads «rava» 7 ∧ text[8]? = some "רצו" := by
  unfold reads; decide

theorem unique (i : Nat) (h : reads «rava» i) : i = 9 := by
  have hi : i < text.length := by
    apply Classical.byContradiction; intro hnot; have k : text.length ≤ i := Nat.le_of_not_lt hnot
    have e := h.2.1
    rw [List.getElem?_eq_none k] at e
    contradiction
  have : text.length = 12 := by decide
  have small : i < 12 := by omega
  revert h
  have test : ∀ j : Fin 12, reads «rava» j.val → j.val = 9 := by
    unfold reads; decide
  exact test ⟨i,small⟩

end Talmud.BargainersTense
