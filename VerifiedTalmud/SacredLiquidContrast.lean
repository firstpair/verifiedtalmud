import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 33a:11-13. Rabbi Yoḥanan excludes sacrificial blood from the liquid route. The Gemara adduces sacred status independently.
MODEL: Consider only these two routes, with ordinary blood qualifying where it is poured out like water.
-/
namespace Talmud.SacredLiquidContrast
open Catalog

def test (v : Person) (sacred liquid : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (sacred ∨ (liquid ∧ ¬sacred))

theorem criterion (s l : Prop) :
    (test «rabbi-yochanan-b-napacha» s l ∧ ¬test «rabbi-yochanan-b-napacha» s False) ↔ l ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (s l : Prop) :
    (test «rabbi-yochanan-b-napacha» s l ∧ ¬test «rabbi-yochanan-b-napacha» False l) ↔ s ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.SacredLiquidContrast
