import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:1:9. The Jerusalem courtyard question draws on Rabbi Zechariah’s example for uniform requirements.
MODEL: For the proposed analogy let a be an independent prior check, c the special duty and u the requirement of uniformity. Test whether the independent practice can substitute, without deciding the later qualification.
-/
namespace Talmud.CourtyardInspectionUniformity
open Catalog

def test (v : Person) (a c u : Prop) := v=«rebbi-zachariah-the-son-in-law-of-rebbi-levi» ∧ (c ∧ (u ∨ ¬a))

theorem criterion (a c : Prop) :
    test «rebbi-zachariah-the-son-in-law-of-rebbi-levi» a c True ∧ ¬test «rebbi-zachariah-the-son-in-law-of-rebbi-levi» a c False ↔ a ∧ c := by
  simp [test] at * <;> grind

theorem boundary (c u : Prop) :
    (test «rebbi-zachariah-the-son-in-law-of-rebbi-levi» False c u ↔ test «rebbi-zachariah-the-son-in-law-of-rebbi-levi» True c u) ↔ ¬c ∨ u := by
  simp [test] at * <;> grind

end Talmud.CourtyardInspectionUniformity
