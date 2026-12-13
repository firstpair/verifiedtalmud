import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:3:25. Rabbi Yehuda limits Hillel’s school exemption while Rabbi Nathan’s report addresses rose and iris oils.
MODEL: Among the three oils record exemption flags for spikenard, rose and iris. Leave the first unconstrained in Rabbi Nathan’s report.
-/
namespace Talmud.PerfumedOilReports
open Catalog

def test (v : Person) (s r i : Prop) := ¬r ∧ ¬i ∧ (v=«rabbi-natan-habavli» ∨ v=«rabbi-yehudah-b-ilai» ∧ s)

theorem criterion (s r i : Prop) :
    test «rabbi-natan-habavli» s r i ∧ ¬test «rabbi-yehudah-b-ilai» s r i ↔ ¬s ∧ ¬r ∧ ¬i := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (s r i : Prop) (h : test «rabbi-yehudah-b-ilai» s r i) :
    test «rabbi-natan-habavli» (¬s) r i ∧ test «rabbi-natan-habavli» s r i ∧ ¬test «rabbi-yehudah-b-ilai» (¬s) r i := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.PerfumedOilReports
