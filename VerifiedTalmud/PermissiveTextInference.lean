import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:1:11. Rabbi Zeira answers the inspection question by distinguishing a permissive text from a source of violation.
MODEL: Let p identify a permissive function, i the disputed inspection and b an independent prohibition. Test whether the inspection rule supplies the only objection, keeping independent restrictions outside the answer.
-/
namespace Talmud.PermissiveTextInference
open Catalog

def test (v : Person) (p i b : Prop) := v=«rav-zera» ∧ (b ∨ (i ∧ ¬p))

theorem criterion (i b : Prop) :
    test «rav-zera» False i b ∧ ¬test «rav-zera» True i b ↔ i ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (p b : Prop) :
    (test «rav-zera» p True b ↔ test «rav-zera» p False b) ↔ p ∨ b := by
  simp [test] at * <;> grind

end Talmud.PermissiveTextInference
