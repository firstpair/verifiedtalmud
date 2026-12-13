import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:3:3. Rav includes the discrepancy in the comparison base in reply to a fifth versus a sixth.
MODEL: Use exact price units and positive discrepancy for the five-for-six proportion without deciding rescission rights.
-/
namespace Talmud.CombinedSixthBase
open Catalog

def test (v : Person) (d g : Nat) := v=«rav» ∧ (0<g ∧ 6*g=d+g)

theorem criterion (d g : Nat) :
    test «rav» d g ↔ 0<g ∧ 5*g=d := by
  simp [test] at * <;> grind

theorem boundary (d g h : Nat) (q : test «rav» d g) (r : test «rav» d h) :
    g=h ∧ d+g=6*h ∧ d≥5 := by
  simp [test] at * <;> grind

end Talmud.CombinedSixthBase
