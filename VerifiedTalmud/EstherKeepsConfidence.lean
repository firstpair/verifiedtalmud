import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 13a:22-23. The king’s inducements and the further gathering after Mordecai’s advice leave Esther’s origin undisclosed.
MODEL: Test the attempted route from the final gathering to jealousy and from jealousy to disclosure as two hypothetical implications. Assume the gathering and nondisclosure. Do not attribute the second implication to Mordecai or infer Esther’s emotions.
-/
namespace Talmud.EstherKeepsConfidence
open Catalog

def test (v w : Person) (a b j : Prop) := v=«esther» ∧ w=«mordekhai» ∧ ((a → j) ∧ (b → ¬j))

theorem criterion (a b : Prop) :
    (∃ j : Prop, test «esther» «mordekhai» a b j) ↔ ¬(a ∧ b) := by
  constructor
  · rintro ⟨j,_,_,h,q⟩ ⟨ha,hb⟩
    exact q hb (h ha)
  · exact fun h => ⟨a,rfl,rfl,id,fun hb ha => h ⟨ha,hb⟩⟩

theorem boundary (a b : Prop) :
    (test «esther» «mordekhai» a b True ∧ test «esther» «mordekhai» a b False) ↔ ¬a ∧ ¬b := by
  simp [test,«esther»,«mordekhai»] at * <;> grind

end Talmud.EstherKeepsConfidence
