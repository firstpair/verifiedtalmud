import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 2:3:2. Rabbi Yoḥanan and Reish Lakish distinguish same-color overwriting from a change between ink and vermilion.
MODEL: Mark the two colors by truth values. Test successive pairs independently without aggregating liabilities on a single Sabbath.
-/
namespace Talmud.InkLayerReversal
open Catalog

def test (v : Person) (old fresh : Prop) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish») ∧ ((old ∧ ¬fresh) ∨ (¬old ∧ fresh))

theorem criterion (a b c : Prop) (h : test «rabbi-yochanan-b-napacha» a b) (k : test «rabbi-shimon-b-lakish» b c) :
    (a ↔ c) ∧ ¬test «rabbi-yochanan-b-napacha» a c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rabbi-shimon-b-lakish» a c) :
    (test «rabbi-yochanan-b-napacha» a b ↔ ¬test «rabbi-shimon-b-lakish» b c) ∧ (test «rabbi-yochanan-b-napacha» a b ∨ test «rabbi-shimon-b-lakish» b c) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.InkLayerReversal
