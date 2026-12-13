import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:4:20. Rabbi’s report dates the decree to David’s reign, reconciled with a famine dating.
MODEL: Take famine and reign as inclusive intervals with one proposed decree date shared by both. Use relative dates only, without reconstructing a calendar.
-/
namespace Talmud.VetchDecreeDating
open Catalog

def test (v w : Person) (a b c d t : Nat) := v=«rabi» ∧ w=«king-david» ∧ (a≤t ∧ t≤b ∧ c≤t ∧ t≤d)

theorem criterion (a b c d t : Nat) (q : test «rabi» «king-david» a b c d t) :
    test «rabi» «king-david» a b c d (max a c) ∧ test «rabi» «king-david» a b c d (min b d) := by
  simp [test, «rabi», «king-david»] at * <;> omega

theorem boundary (a b c d t x : Nat) (q : test «rabi» «king-david» a b c d t) :
    test «rabi» «king-david» a b c d (t+x) ↔ x≤min (b-t) (d-t) := by
  simp [test, «rabi», «king-david»] at * <;> omega

end Talmud.VetchDecreeDating
