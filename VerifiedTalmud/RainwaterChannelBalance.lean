import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 12a:14. Rabbi Hiyya bar Abba transmits Rabbi Yohanan’s attribution of the example with twenty-one natural and nineteen channeled seah.
MODEL: Test the arithmetic of a strict natural majority at the stated forty seah, without deriving a general rule about acceptable channeling.
-/
namespace Talmud.RainwaterChannelBalance
open Catalog

def test (v w : Person) (r d : Nat) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (r+d=40 ∧ d<r)

theorem criterion (r d : Nat) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» r d ↔ (r+d=40 ∧ 21≤r ∧ d≤19) := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (r d k : Nat) (h : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» r d) (q : k≤r) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» (r-k) (d+k) ↔ k≤r-21 := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RainwaterChannelBalance
