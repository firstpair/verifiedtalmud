import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:6:8. Rabbi Yaakov bar Aha reports Rabbi Yohanan’s one-sided concession to strictness, followed by a reciprocity objection.
MODEL: Test whether concession alone accounts for reciprocal marriages. Allow a further independent reason in the reverse direction without choosing one.
-/
namespace Talmud.SchoolsAndReciprocity
open Catalog

def test (v w : Person) (a b r : Prop) := v=«rabbi-yaakov-b-acha» ∧ w=«rabbi-yochanan-b-napacha» ∧ (a ∧ (b ∨ r))

theorem criterion (a b r : Prop) (h : test «rabbi-yaakov-b-acha» «rabbi-yochanan-b-napacha» a b r) (k : ¬b) :
    r ∧ ¬test «rabbi-yaakov-b-acha» «rabbi-yochanan-b-napacha» a b False := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-yaakov-b-acha» «rabbi-yochanan-b-napacha» a b True ∧ ¬test «rabbi-yaakov-b-acha» «rabbi-yochanan-b-napacha» a b False ↔ a ∧ ¬b := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SchoolsAndReciprocity
