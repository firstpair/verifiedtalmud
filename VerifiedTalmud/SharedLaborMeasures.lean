import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 93b:3. Rav Pappa reports Rava’s argument for a common measure by analogy to four indispensable supports.
MODEL: Compare one threshold with two equal personal thresholds pooled for the two actors. Do not assign the earlier unnamed sides.
-/
namespace Talmud.SharedLaborMeasures
open Catalog

def test (v w : Person) (m n : Nat) := v=«rav-pappa» ∧ w=«rava» ∧ 0<m ∧ m≤n

theorem criterion (m n : Nat) :
    test «rav-pappa» «rava» m n ∧ n<2*m ↔ m≤n ∧ n-m<m := by
  simp [test,«rav-pappa»,«rava»] at * <;> grind

theorem boundary (m n k : Nat) (h : test «rav-pappa» «rava» m n) :
    n+k<2*m ↔ n-m+k<m := by
  simp [test,«rav-pappa»,«rava»] at * <;> grind

end Talmud.SharedLaborMeasures
