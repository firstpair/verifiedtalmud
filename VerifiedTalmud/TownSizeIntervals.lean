import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:6:2. Rabbi Meir puts the town between five and ten, Rabbi Yehuda between a hundred and a tribal majority.
MODEL: Use inclusive numerical endpoints through ten and stop short of a strict majority. No ruling on population membership.
-/
namespace Talmud.TownSizeIntervals
open Catalog

def test (v : Person) (tribe town : Nat) := if v=«rabbi-meir» then 5≤town ∧ town≤10 else 100≤town ∧ 2*town≤tribe

theorem separation (t a b : Nat) (h : test «rabbi-meir» t a) (k : test «rabbi-yehudah-b-ilai» t b) :
    a+90≤b := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem possible (t : Nat) :
    (∃ b, test «rabbi-yehudah-b-ilai» t b) ↔ 200≤t := by
  constructor
  · rintro ⟨b,h⟩; simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at h; omega
  · intro h; exact ⟨100,by simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega⟩

end Talmud.TownSizeIntervals
