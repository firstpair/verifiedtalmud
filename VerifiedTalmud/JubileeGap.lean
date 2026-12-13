import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 8b:9-10. Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka separates initial Jubilee sanctity from homecoming at the court’s shofar.
MODEL: Count elapsed slots from the new year up to the sounding, excluding the sounding itself.
-/
namespace Talmud.JubileeGap
open Catalog

def test (v : Person) (shofar now : Nat) := v=«rabbi-yishmael-b-yohanan-b-berokah» ∧ now<shofar

theorem cross (s a n : Nat) :
    (test «rabbi-yishmael-b-yohanan-b-berokah» s a ∧ ¬test «rabbi-yishmael-b-yohanan-b-berokah» s (a+n)) ↔ a<s ∧ s-a≤n := by
  simp [test] at * <;> omega

theorem identify (s x : Nat) :
    (test «rabbi-yishmael-b-yohanan-b-berokah» s x ∧ ¬test «rabbi-yishmael-b-yohanan-b-berokah» s (x+1)) ↔ s=x+1 := by
  simp [test] at * <;> omega

end Talmud.JubileeGap
