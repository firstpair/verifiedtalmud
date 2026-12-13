import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 98b:6-8. The twenty-eight and thirty cubit curtains leave different portions exposed under the two beam profiles.
MODEL: Symmetric lengths across a ten-cubit roof, allowing one additional cubit per side for Rabbi Neḥemya’s profile. Count remaining vertical exposure.
-/
namespace Talmud.CurtainReach
open Catalog

def test (v : Person) (length : Nat) := (if v=«rabbi-yehudah-b-ilai» then 10 else 11) - (length-10)/2

theorem sockets (l : Nat) :
    (test «rabbi-yehudah-b-ilai» l=0 ∧ test «rabbi-nehemiyah» l>0) ↔ l=30 ∨ l=31 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> omega

theorem reconstruct (l : Nat) (h : l%2=0) :
    test «rabbi-yehudah-b-ilai» l=1 ∧ test «rabbi-nehemiyah» l=2 ↔ l=28 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> omega

end Talmud.CurtainReach
