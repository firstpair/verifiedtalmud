import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:8:12. Rabbi Ammi’s ruling at Gadara prompts Rabbi Abba bar Mamal to compare parboiled food with lupines.
MODEL: Test whether further cooking by fire explains the proposed difference. Flags p and l indicate unfinished food and r indicates a permission for the first alone. Apply only the distinction in Rabbi Yose’s response.
-/
namespace Talmud.ParboilingFireDistinction
open Catalog

def test (v w : Person) (p l r : Prop) := v=«rabbi-ammi» ∧ w=«rebbi-abba-b-rebbi-mamal» ∧ ((r ↔ p ∧ ¬l))

theorem criterion (p l : Prop) :
    test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» p l True ∨ test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» l p True ↔ ¬(p ↔ l) := by
  simp [test,«rabbi-ammi»,«rebbi-abba-b-rebbi-mamal»] at * <;> grind

theorem boundary (p l : Prop) (q : test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» p l False) (h : test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» l p False) :
    (p ↔ l) ∧ test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» (¬p) (¬l) False := by
  simp [test,«rabbi-ammi»,«rebbi-abba-b-rebbi-mamal»] at * <;> grind

end Talmud.ParboilingFireDistinction
