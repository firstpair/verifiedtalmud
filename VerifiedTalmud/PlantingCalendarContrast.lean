import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 2:1:21. Rabbi Yose and Rabbi Yehuda reverse the treatment of inadvertent planting on Sabbath and in the seventh year.
MODEL: Compare retention under one applicable calendar prohibition, using s for Sabbath and i for deliberate planting.
-/
namespace Talmud.PlantingCalendarContrast
open Catalog

def test (v : Person) (s i : Prop) := ¬i ∧ (v=«rabbi-yose-b-chalafta» ∧ s ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬s)

theorem criterion (s i : Prop) :
    (test «rabbi-yose-b-chalafta» s i ↔ test «rabbi-yehudah-b-ilai» s i) ↔ i := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (s i t : Prop) (h : test «rabbi-yose-b-chalafta» s i) :
    (test «rabbi-yehudah-b-ilai» t i ↔ ¬t) ∧ ¬test «rabbi-yehudah-b-ilai» s i := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.PlantingCalendarContrast
