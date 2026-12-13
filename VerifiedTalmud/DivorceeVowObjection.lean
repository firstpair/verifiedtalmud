import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 35a:16-17. Rabbi Zeira reports Shmuel’s oath distinction and a document challenges an exclusive interpretation.
MODEL: For the divorced claimant only, compare permitting an oath with requiring it exclusively. Assume the reported vow meets the alternative safeguard.
-/
namespace Talmud.DivorceeVowObjection
open Catalog

def test (j w : Person) (r o v : Prop) := j=«rav-zera» ∧ w=«shmuel-(amora)» ∧ (o ∨ ¬r ∧ v)

theorem criterion (o x : Prop) :
    test «rav-zera» «shmuel-(amora)» False o x ∧ ¬test «rav-zera» «shmuel-(amora)» True o x ↔ x ∧ ¬o := by
  simp [test,«rav-zera»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r x : Prop) :
    test «rav-zera» «shmuel-(amora)» r True x ∧ ¬test «rav-zera» «shmuel-(amora)» r False x ↔ r ∨ ¬x := by
  simp [test,«rav-zera»,«shmuel-(amora)»] at * <;> grind

end Talmud.DivorceeVowObjection
