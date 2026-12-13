import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:2:4. Rabbi Zeira reports protective measures that add a fifth for one doubtful tithe but remove it for another.
MODEL: Let h designate the priestly portion rather than second tithe and compare the stated starting rule with the protective revision.
-/
namespace Talmud.OppositeFifthFences
open Catalog

def test (v : Person) (h r : Prop) := v=«rav-zera» ∧ ((h ∧ r) ∨ (¬h ∧ ¬r))

theorem criterion (h r : Prop) :
    test «rav-zera» h r ↔ ¬test «rav-zera» h (¬r) := by
  simp [test] at * <;> grind

theorem boundary (h r : Prop) :
    test «rav-zera» h r ↔ test «rav-zera» (¬h) (¬r) := by
  simp [test] at * <;> grind

end Talmud.OppositeFifthFences
