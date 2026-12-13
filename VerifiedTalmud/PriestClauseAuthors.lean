import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 12b:3-4. Rav Hisda separates the clauses, Rav Yosef proposes a single redactor and Rava a single authority agreeing with Rabbi Meir on just one point.
MODEL: Use u for a common source in the proposed sense, r for editorial synthesis, and a and b for agreement with Meir on the two points. Encode Rava’s one-of-two assertion without assigning its order.
-/
namespace Talmud.PriestClauseAuthors
open Catalog

def test (v : Person) (u r a b : Prop) := (v=«rav-chisda» ∧ ¬u ∧ ¬r ∧ ¬a ∧ b) ∨ (v=«rav-yosef-b-chiyya» ∧ u ∧ r ∧ ¬a ∧ b) ∨ (v=«rava» ∧ u ∧ ¬r ∧ ¬(a ↔ b))

theorem criterion (a b : Prop) :
    test «rav-chisda» False False a b ↔ test «rav-yosef-b-chiyya» True True a b ∧ test «rava» True False a b := by
  simp [test,«rav-chisda»,«rav-yosef-b-chiyya»,«rava»] at * <;> grind

theorem boundary (u r a b : Prop) (q : test «rav-chisda» u r a b ∨ test «rav-yosef-b-chiyya» u r a b ∨ test «rava» u r a b) :
    (a → u ∧ ¬r) ∧ (r → ¬a ∧ b) := by
  simp [test,«rav-chisda»,«rav-yosef-b-chiyya»,«rava»] at * <;> grind

end Talmud.PriestClauseAuthors
