import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:1:13. Rabbi Yaakov bar Aha reports Rabbi Yehuda bar Pazi’s preservation of sanctification despite later discovery.
MODEL: Model applicability of the stated defense only, with an actual sanctification at s and discovery at d. Discovery at or before the decision lies outside the defense.
-/
namespace Talmud.LaterPerjuryCalendar
open Catalog

def test (v w : Person) (h : Prop) (s d : Nat) := v=«rabbi-yaakov-b-acha» ∧ w=«rabbi-yehudah-b-pazi» ∧ (h ∧ s<d)

theorem criterion (s d n : Nat) (h : Prop) (q : test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h s d) :
    test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h (s+n) d ↔ n<d-s := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-yehudah-b-pazi»] at * <;> grind

theorem boundary (s d n : Nat) (h : Prop) (q : test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h s d) :
    test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h (s+n) (d+n) ∧ ¬test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h d s := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-yehudah-b-pazi»] at * <;> grind

end Talmud.LaterPerjuryCalendar
