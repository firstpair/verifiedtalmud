import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:1:24. Resh Lakish contrasts the relative acknowledged in wealth alone with Israel called kin even in distress.
MODEL: Model recognition across both poles of the parable. The human pattern is illustrative only.
-/
namespace Talmud.RecognitionOfKin
open Catalog

def test (v : Person) (divine wealthy : Prop) := v=«rabbi-shimon-b-lakish» ∧ (divine ∨ wealthy)

theorem criterion (a b : Prop) :
    (test «rabbi-shimon-b-lakish» False a ↔ test «rabbi-shimon-b-lakish» False b) ∧ test «rabbi-shimon-b-lakish» True a ∧ test «rabbi-shimon-b-lakish» True b ↔ (a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) :
    (∀ w : Prop, test «rabbi-shimon-b-lakish» d w) ↔ d := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h w
    simp [test,h]

end Talmud.RecognitionOfKin
