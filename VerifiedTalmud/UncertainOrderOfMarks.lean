import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 87b:14. Rava understands Yehoshua’s response to uncertain order as pure, against the first opinion.
MODEL: For two distinct onset dates let known mean their order is established. Test the classification under disclosure of the order.
-/
namespace Talmud.UncertainOrderOfMarks
open Catalog

def test (v : Person) (interpreter : Person) (firstView known : Prop) (mark hair : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ interpreter=«rava» ∧ (known ∧ mark<hair ∨ ¬known ∧ firstView)

theorem criterion (k : Prop) (m h : Nat) :
    (test «rabbi-yehoshua-b-hananyah» «rava» True k m h ↔ test «rabbi-yehoshua-b-hananyah» «rava» False k m h) ↔ k := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rava»] at * <;> grind

theorem boundary (m h : Nat) (_n : m≠h) :
    (test «rabbi-yehoshua-b-hananyah» «rava» True False m h ↔ test «rabbi-yehoshua-b-hananyah» «rava» True True m h) ↔ ¬(test «rabbi-yehoshua-b-hananyah» «rava» False False m h ↔ test «rabbi-yehoshua-b-hananyah» «rava» False True m h) := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rava»] at * <;> grind

end Talmud.UncertainOrderOfMarks
