import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 75a:10-13. The stature traditions of Meir and Judah challenge a doorway reading of Yoḥanan’s opening. The answer makes it a window.
MODEL: Compare only vertical clearances for upright passage in the homiletical descriptions, in cubits.
-/
namespace Talmud.GateApertures
open Catalog

def stature (v : Person) := if v=«rabbi-meir» then 200 else 100
def opening (v : Person) := if v=«rabbi-yochanan-b-napacha» then 20 else 0

theorem shortfall :
    opening «rabbi-yochanan-b-napacha» < stature «rabbi-yehudah-b-ilai» ∧ stature «rabbi-meir» = 10*opening «rabbi-yochanan-b-napacha» := by
  simp [opening,stature,«rabbi-meir»,«rabbi-yehudah-b-ilai»]

theorem gap (n : Nat) :
    stature «rabbi-yehudah-b-ilai»≤opening «rabbi-yochanan-b-napacha»+n ∧ opening «rabbi-yochanan-b-napacha»+n<stature «rabbi-meir» ↔ 80≤n ∧ n<180 := by
  simp [opening,stature,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega

end Talmud.GateApertures
