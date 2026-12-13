import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:1:12. Rabbi Yehuda reverses the Sabbath and sabbatical planting schedules in the comparison cited about inadvertence.
MODEL: Model uprooting alone. Let s mean Sabbath rather than the seventh year, i deliberate planting and y selecting Rabbi Yehuda’s account.
-/
namespace Talmud.PlantingPolicyExchange
open Catalog

def test (v : Person) (s i y : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (i ∨ (s ↔ y))

theorem criterion (s i : Prop) :
    test «rabbi-yehudah-b-ilai» s i True ∧ test «rabbi-yehudah-b-ilai» s i False ↔ i := by
  simp [test] at * <;> grind

theorem boundary (s i y : Prop) :
    (test «rabbi-yehudah-b-ilai» s i y ↔ test «rabbi-yehudah-b-ilai» (¬s) i (¬y)) ∧ (¬test «rabbi-yehudah-b-ilai» s i y → test «rabbi-yehudah-b-ilai» (¬s) i y) := by
  simp [test] at * <;> grind

end Talmud.PlantingPolicyExchange
