import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 86b:3. Rabbi Hiyya bar Abba transmits Rabbi Yohanan’s report requiring six complete periods.
MODEL: Count whole periods from the first eligible boundary. Exclude any initial fraction and do not fix modern hours.
-/
namespace Talmud.SixCompleteIntervals
open Catalog

def test (v w : Person) (s t : Nat) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (s+6≤t)

theorem criterion (s t : Nat) (_h : s≤t) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» s t ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» (s+1) t ↔ t=s+6 := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s t k : Nat) (h : s≤t) (_q : ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» s t) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» s (t+k) ↔ 6-(t-s)≤k := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SixCompleteIntervals
