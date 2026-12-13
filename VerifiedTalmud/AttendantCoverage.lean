import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 147b:7. Rabbi Hiyya bar Abba transmits Rabbi Yohanan’s coverage condition for bath attendants.
MODEL: Track head coverage separately from a strict majority of body units. Count covered and uncovered portions of the same body independently of the head.
-/
namespace Talmud.AttendantCoverage
open Catalog

def test (v w : Person) (h : Prop) (c u : Nat) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (h ∧ u<c)

theorem criterion (h : Prop) (c u : Nat) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» h c u ↔ h ∧ c+u<2*c := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (h : Prop) (c u k : Nat) (q : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» h c u) (p : k≤c) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» h (c-k) (u+k) ↔ 2*k<c-u := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AttendantCoverage
