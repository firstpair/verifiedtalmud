import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24a:16-19. Rav reads the exclusion of a double-backed fetus as extending the prohibition to the in-utero case.
MODEL: Fix the stated immature age class in each species. Distinguish emergence and the exceptional form in the text, restricting the model to Rav’s reading of the baraita.
-/
namespace Talmud.WombExceptionScope
open Catalog

def test (v : Person) (e x : Prop) := v=«rav» ∧ (e ∨ x)

theorem criterion (e x : Prop) :
    test «rav» e x ∧ ¬test «rav» e False ↔ ¬e ∧ x := by
  simp [test] at * <;> grind

theorem boundary (x : Prop) :
    (∀ e : Prop, test «rav» e x) ↔ x := by
  constructor
  · exact fun h => ((h False).2).resolve_left id
  · exact fun h e => ⟨rfl,Or.inr h⟩

end Talmud.WombExceptionScope
