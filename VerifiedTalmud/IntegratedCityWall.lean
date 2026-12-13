import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 3:4:12. Rabbi Yehuda excludes a house itself built as the wall. Rabbi Shimon counts its outer wall as the city wall.
MODEL: Take an otherwise qualifying city enclosure. Distinguish an independent wall from the only disputed segment supplied by a house.
-/
namespace Talmud.IntegratedCityWall
open Catalog

def test (v : Person) (independent house : Prop) := v=«rabbi-yehudah-b-ilai» ∧ independent ∨ v=«shimon-bar-yochai» ∧ (independent ∨ house)

theorem criterion (i h : Prop) :
    test «shimon-bar-yochai» i h ∧ ¬test «rabbi-yehudah-b-ilai» i h ↔ h ∧ ¬i := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (i h : Prop) :
    (test «rabbi-yehudah-b-ilai» i h ↔ test «shimon-bar-yochai» i h) ↔ (h → i) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.IntegratedCityWall
