import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 60b:4. Rabbi Yohanan and Rabbi Hanina give five and seven on each sandal in the discussion of ornament.
MODEL: Treat the numbers as inclusive per-sandal upper bounds for the ornamental case. Exclude reinforcement.
-/
namespace Talmud.SandalPairLimits
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yochanan-b-napacha» ∧ a≤5 ∧ b≤5 ∨ v=«rabbi-chanina-b-chama» ∧ a≤7 ∧ b≤7

theorem criterion (a b : Nat) :
    test «rabbi-chanina-b-chama» a b ∧ ¬test «rabbi-yochanan-b-napacha» a b ↔ 6≤max a b ∧ max a b≤7 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chanina-b-chama»] at * <;> grind

theorem boundary (a b : Nat) (_q : test «rabbi-chanina-b-chama» a b) (h : a+b=10) :
    test «rabbi-yochanan-b-napacha» a b ↔ a=b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chanina-b-chama»] at * <;> grind

end Talmud.SandalPairLimits
