import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 73a:16-17. Rami bar Hama asks Rav Hisda about a father and son or teacher and student, with no additional residents in the answer.
MODEL: Let o mean other residents, e an eiruv requirement and b sufficiency of the stated alley arrangement. Outside the answer’s scope leave both decisions open.
-/
namespace Talmud.RelatedResidentsScope
open Catalog

def test (v w : Person) (o e b : Prop) := v=«rami-b-hama» ∧ w=«rav-chisda» ∧ ((¬o → ¬e ∧ b))

theorem criterion (o e b : Prop) (q : test «rami-b-hama» «rav-chisda» o e b) (k : e ↔ b) :
    o ∧ test «rami-b-hama» «rav-chisda» o (¬e) (¬b) := by
  simp [test,«rami-b-hama»,«rav-chisda»] at * <;> grind

theorem boundary (e b : Prop) :
    test «rami-b-hama» «rav-chisda» True e b ∧ ¬test «rami-b-hama» «rav-chisda» False e b ↔ e ∨ ¬b := by
  simp [test,«rami-b-hama»,«rav-chisda»] at * <;> grind

end Talmud.RelatedResidentsScope
