import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 66b:15-16. Rabbi Yehoshua challenges Rabbi Eliezer’s inference by distinguishing the destination of the changed designation.
MODEL: Test only whether the two proposed changes point toward a category involving misuse.
-/
namespace Talmud.DesignationDirection
open Catalog

def test (v : Person) (source target : Prop) := if v=«rabbi-eliezer-b-hyrcanus» then source else target

theorem distinguish (s t : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» s t ∧ ¬test «rabbi-yehoshua-b-hananyah» s t) ↔ s ∧ ¬t := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem reverse (s t : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» s t ∧ ¬test «rabbi-yehoshua-b-hananyah» s t) ↔ test «rabbi-yehoshua-b-hananyah» t s ∧ ¬test «rabbi-eliezer-b-hyrcanus» t s := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.DesignationDirection
