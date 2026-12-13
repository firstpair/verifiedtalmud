import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 149b:5. Rabbi Yaakov son of Yaakov’s daughter excludes drawing lots for weekday portions on a Festival.
MODEL: Contrast the given exclusion with the rejected suggestion that avoiding disputes might create an exception. Track only this impediment, using f for Festival, d for ordinary portions and q for contention.
-/
namespace Talmud.WeekdayPortionExclusion
open Catalog

def test (v : Person) (u f d q : Prop) := v=«rav-yaakov-son-of-yaakovs-daughter» ∧ (f ∧ d ∧ ¬(u ∧ q))

theorem criterion (f d q : Prop) :
    test «rav-yaakov-son-of-yaakovs-daughter» False f d q ∧ ¬test «rav-yaakov-son-of-yaakovs-daughter» True f d q ↔ f ∧ d ∧ q := by
  simp [test] at * <;> grind

theorem boundary (u f d : Prop) :
    (test «rav-yaakov-son-of-yaakovs-daughter» u f d True ↔ test «rav-yaakov-son-of-yaakovs-daughter» u f d False) ↔ ¬u ∨ ¬f ∨ ¬d := by
  simp [test] at * <;> grind

end Talmud.WeekdayPortionExclusion
