import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:1:2. Rabbi Yoḥanan connects the vineyard clearing and ruined vineyard. The ensuing description allows four sides, three sides or two opposite sides.
MODEL: Assume a large vineyard with the required surviving quantity. Compare the geometries of its surviving sides only, labeling the four compass points.
-/
namespace Talmud.VineyardOppositeMargins
open Catalog

def test (v : Person) (north east south west : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((north ∧ south) ∨ (east ∧ west))

theorem criterion (n e s w : Prop) (h : test «rabbi-yochanan-b-napacha» n e s w) :
    ¬test «rabbi-yochanan-b-napacha» False e s w ↔ n ∧ s ∧ ¬(e ∧ w) := by
  simp [test] at * <;> grind

theorem boundary (n e s w : Prop) :
    test «rabbi-yochanan-b-napacha» False e s w ∧ test «rabbi-yochanan-b-napacha» n False s w ∧ test «rabbi-yochanan-b-napacha» n e False w ∧ test «rabbi-yochanan-b-napacha» n e s False ↔ n ∧ e ∧ s ∧ w := by
  simp [test] at * <;> grind

end Talmud.VineyardOppositeMargins
