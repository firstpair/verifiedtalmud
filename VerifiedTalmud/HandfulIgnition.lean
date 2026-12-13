import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 15a:4. Rabbi Ḥanina requires ignition and Rabbi Yoḥanan ignition of most of the handful.
MODEL: Measure an ignited portion in common integral units. Only compare timing of permission.
-/
namespace Talmud.HandfulIgnition
open Catalog

def test (v : Person) (total part : Nat) := if v=«rabbi-chanina-b-chama» then 0<part else total<2*part

theorem span (n p : Nat) :
    (test «rabbi-chanina-b-chama» n p ∧ ¬test «rabbi-yochanan-b-napacha» n p) ↔ 1≤p ∧ p≤n/2 := by
  simp [test,«rabbi-chanina-b-chama»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem minimal (n : Nat) :
    test «rabbi-yochanan-b-napacha» n (n/2+1) ∧ ¬test «rabbi-yochanan-b-napacha» n (n/2) := by
  simp [test,«rabbi-chanina-b-chama»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.HandfulIgnition
