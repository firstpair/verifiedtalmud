import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 24a:30. The passage contrasts Moses on visiting parental sin on children with Ezekiel on the soul that sinned.
MODEL: Model exposure on either ground under the first reading and on personal sin alone under the second, setting other qualifications aside.
-/
namespace Talmud.EzekielPersonalScope
open Catalog

def test (v : Person) (parent own : Prop) := v=«moses» ∧ (parent ∨ own) ∨ v=«ezekiel» ∧ own

theorem criterion (p o : Prop) :
    test «moses» p o ∧ ¬test «ezekiel» p o ↔ p ∧ ¬o := by
  simp [test,«moses»,«ezekiel»] at * <;> grind

theorem boundary (p o : Prop) :
    (∀ q : Prop, test «moses» q o ↔ test «ezekiel» p o) ↔ o := by
  constructor
  · intro h
    simpa [test,«moses»,«ezekiel»] using h True
  · intro h q
    simp [test,«moses»,«ezekiel»,h]

end Talmud.EzekielPersonalScope
