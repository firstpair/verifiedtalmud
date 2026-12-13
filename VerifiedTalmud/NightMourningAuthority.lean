import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 100b:18-19. Rabbi Yehuda distinguishes the original day from later generations while Rabbi locates nighttime mourning in rabbinic law.
MODEL: Compare the proposed Torah restriction in the inaugural and later cases. Hold the shared daytime baseline fixed and apply Rabbi’s denial of Torah force at night only. No inference about separate rabbinic restrictions.
-/
namespace Talmud.NightMourningAuthority
open Catalog

def test (v : Person) (n l : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ (¬n ∨ l)) ∨ (v=«rabi» ∧ ¬n)

theorem criterion (n l : Prop) :
    test «rabbi-yehudah-b-ilai» n l ∧ ¬test «rabi» n l ↔ n ∧ l := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabi»] at * <;> grind

theorem boundary (n : Prop) :
    (test «rabbi-yehudah-b-ilai» n True ↔ test «rabbi-yehudah-b-ilai» n False) ↔ test «rabi» n True := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabi»] at * <;> grind

end Talmud.NightMourningAuthority
