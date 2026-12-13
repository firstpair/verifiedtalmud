import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 6a:7-8. Rava’s conditional joining across two diaspora days is challenged for the paired days of Rosh Hashanah.
MODEL: Following the English explanation, preparation on the second day is covered either by that day being ordinary or by a valid first-day arrangement.
-/
namespace Talmud.ConditionalFestivalJoining
open Catalog

def test (v : Person) (firstHoly secondHoly prepared : Prop) := v=«rava» ∧ (¬secondHoly ∨ ¬firstHoly ∧ prepared)

theorem criterion (f s : Prop) :
    ¬test «rava» f s True ↔ f ∧ s := by
  simp [test] at * <;> grind

theorem boundary (f s : Prop) :
    test «rava» f s True ∧ ¬test «rava» f s False ↔ ¬f ∧ s := by
  simp [test] at * <;> grind

end Talmud.ConditionalFestivalJoining
