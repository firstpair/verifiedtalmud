import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 45a:6-8. Shmuel limits Rabbi Shimon’s set-aside class to figs and raisins. Rabbi Yehuda explains the broader baraita.
MODEL: Restrict to fruit deliberately put up for drying. Test the need for preparation, including leftovers.
-/
namespace Talmud.DryingFruitReadings
open Catalog

def test (v : Person) (special prepared : Prop) := prepared ∨ (v=«shimon-bar-yochai» ∧ ¬special)

theorem gap (s p : Prop) :
    (test «shimon-bar-yochai» s p ∧ ¬test «rabbi-yehudah-b-ilai» s p) ↔ ¬s ∧ ¬p := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem uniform (p : Prop) :
    (test «shimon-bar-yochai» True p ∧ test «shimon-bar-yochai» False p) ↔ test «rabbi-yehudah-b-ilai» False p := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.DryingFruitReadings
