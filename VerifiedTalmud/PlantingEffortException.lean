import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 79a:6. Rav Pappa distinguishes seeds carried to sow from a plant already sown in answering the comparison with fertilizer.
MODEL: Use the five-seed opinion and count fertilizer in single-plant portions. These are counts of different units, not weights or a general processing rule.
-/
namespace Talmud.PlantingEffortException
open Catalog

def test (v : Person) (sown : Prop) (n : Nat) := v=«rav-pappa» ∧ ((sown ∧ 1≤n) ∨ (¬sown ∧ 5≤n))

theorem criterion (n : Nat) :
    test «rav-pappa» True n ∧ ¬test «rav-pappa» False n ↔ 0<n ∧ n≤4 := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (_h : test «rav-pappa» True n) :
    test «rav-pappa» False (n+k) ↔ 5-n≤k := by
  simp [test] at * <;> grind

end Talmud.PlantingEffortException
