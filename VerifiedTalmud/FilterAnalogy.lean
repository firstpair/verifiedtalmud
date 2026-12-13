import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:10:5. Zeira invokes sifting. Jonah reports initial agreement followed by an objection from the pattern of Festival exceptions.
MODEL: Compare resemblance of the separated layers alone with a stronger analogy also requiring matching exceptions. Leave the Rav versus Samuel transmission discrepancy open.
-/
namespace Talmud.FilterAnalogy
open Catalog

def test (v : Person) (layers exceptionMatch : Prop) := v=«rav-zera» ∧ layers ∨ v=«rabbi-yonah» ∧ layers ∧ exceptionMatch

theorem criterion (l e : Prop) :
    test «rav-zera» l e ∧ ¬test «rabbi-yonah» l e ↔ l ∧ ¬e := by
  simp [test,«rav-zera»,«rabbi-yonah»] at * <;> grind

theorem boundary (l e : Prop) :
    (test «rav-zera» l e ↔ test «rabbi-yonah» l e) ↔ (l → e) := by
  simp [test,«rav-zera»,«rabbi-yonah»] at * <;> grind

end Talmud.FilterAnalogy
