import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:5:9. Rabbi Zeira reports Rabbi Ammi on a public recitation after three hours in Rabbi Yohanan’s time.
MODEL: Model the later defense through an earlier timely reading, distinguishing the public event from fulfillment. Measure endpoints from daybreak and include the third hour.
-/
namespace Talmud.FastDayRecitationTiming
open Catalog

def test (v w : Person) (a b : Nat) := v=«rav-zera» ∧ w=«rabbi-ammi» ∧ (a≤3 ∧ 3<b)

theorem criterion (a b : Nat) (h : test «rav-zera» «rabbi-ammi» a b) :
    a<b ∧ ¬test «rav-zera» «rabbi-ammi» b a := by
  simp [test,«rav-zera»,«rabbi-ammi»] at * <;> grind

theorem boundary (a b d : Nat) (h : test «rav-zera» «rabbi-ammi» a b) :
    test «rav-zera» «rabbi-ammi» (a+d) (b+d) ↔ d≤3-a := by
  simp [test,«rav-zera»,«rabbi-ammi»] at * <;> grind

end Talmud.FastDayRecitationTiming
