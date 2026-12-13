import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:1:21. Rabbi Yudan asks how subsequent acts involving either woman could affect an outsider’s earlier betrothal.
MODEL: Test the two hypothetical outcomes only for a prior claim and a single choice of woman. This does not settle the objection.
-/
namespace Talmud.CoWifeRetroactivity
open Catalog

def test (v : Person) (p a c : Prop) := v=«rabbi-yudan» ∧ (p ∧ ¬a ∧ c)

theorem criterion (p a c : Prop) :
    test «rabbi-yudan» p a c ∧ test «rabbi-yudan» p c a ↔ False := by
  simp [test] at * <;> grind

theorem boundary (p a c : Prop) (h : a ↔ ¬c) :
    (test «rabbi-yudan» p a c ∨ test «rabbi-yudan» p c a) ↔ p := by
  simp [test] at * <;> grind

end Talmud.CoWifeRetroactivity
