import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 54a:16. Rabbi Zeira reports Rav’s thirteen curtains with seven at gates, two at entrances, and corresponding pairs below and above.
MODEL: Audit the mirrored placement by recovering its count from the total. Test the correspondence independently of the reported two.
-/
namespace Talmud.CurtainInventory
open Catalog

def test (v : Person) (teacher : Person) (lower upper : Nat) := v=«rav-zera» ∧ teacher=«rav» ∧ 7+2+lower+upper=13

theorem criterion (l u : Nat) (h : test «rav-zera» «rav» l u) :
    (l=u ↔ l=2 ∧ u=2) := by
  simp [test,«rav-zera»,«rav»] at * <;> grind

theorem boundary (l u : Nat) (h : test «rav-zera» «rav» l u) :
    (l≠u ↔ l+2≤u ∨ u+2≤l) := by
  simp [test,«rav-zera»,«rav»] at * <;> grind

end Talmud.CurtainInventory
