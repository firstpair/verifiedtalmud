import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 23a:5-6. Rabbi Meir treats the rabbinic bar differently from Rabbi Yehuda’s requirement of seven usable days.
MODEL: Partition seven days into unavailable by Torah law, unavailable by decree alone and usable, treating these as the sole limitations.
-/
namespace Talmud.SukkahSevenDayLayers
open Catalog

def test (v : Person) (t r u : Nat) := t+r+u=7 ∧ (v=«rabbi-meir» ∧ t=0 ∨ v=«rabbi-yehudah-b-ilai» ∧ u=7)

theorem criterion (t r u : Nat) :
    test «rabbi-meir» t r u ∧ ¬test «rabbi-yehudah-b-ilai» t r u ↔ r+u=7 ∧ 0<r ∧ t=0 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (t r u : Nat) (q : test «rabbi-meir» t r u) :
    test «rabbi-yehudah-b-ilai» t 0 (u+r) ∧ (test «rabbi-yehudah-b-ilai» t r u ↔ r=0) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SukkahSevenDayLayers
