import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 39a:2. Rabbi Meir marks an age interval from eleven years and a day until twelve years and a day.
MODEL: Work strictly with date boundaries. Let a and b be increasing dates for the eleventh and twelfth anniversaries, with integer day indices. Take the upper boundary as exclusive.
-/
namespace Talmud.MeirAgeInterval
open Catalog

def test (v : Person) (a b t : Nat) := v=«rabbi-meir» ∧ (a<b ∧ a+1≤t ∧ t<b+1)

theorem criterion (a b t : Nat) (q : test «rabbi-meir» a b t) :
    (t-(a+1))+(b+1-t)=b-a ∧ t≤b := by
  simp [test] at * <;> grind

theorem boundary (a b t : Nat) (q : test «rabbi-meir» a b t) :
    (¬test «rabbi-meir» a b (t+1) ↔ t=b) ∧ (¬test «rabbi-meir» a b (t-1) ↔ t=a+1) := by
  simp [test] at * <;> omega

end Talmud.MeirAgeInterval
