import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 16:1:6. Rabbi Yishmael calls destroying written blessings more serious than writing them.
MODEL: Model the difference between writing a text ineligible for rescue and directly destroying it. An accidental loss in this model needs exposure to fire and absence of rescue. Deliberate destruction does not. This tests a difference in risk without assigning penalties.
-/
namespace Talmud.BenedictionRiskDistinction
open Catalog

def test (v : Person) (f r d : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (d ∨ f ∧ ¬r)

theorem criterion (f r : Prop) :
    test «rabbi-yishmael-b-elisha» f r True ∧ ¬test «rabbi-yishmael-b-elisha» f r False ↔ ¬f ∨ r := by
  simp [test] at * <;> grind

theorem boundary (f d : Prop) :
    test «rabbi-yishmael-b-elisha» f False d ∧ ¬test «rabbi-yishmael-b-elisha» f True d ↔ f ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.BenedictionRiskDistinction
