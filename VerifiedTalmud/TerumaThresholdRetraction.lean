import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 32b:7-10. Rav Pappa’s proposal that Abba Shaul requires both amount and value is challenged and retracted.
MODEL: Compare liability for the additional fifth under the proposed conjunction and the value-only reading of Abba Shaul. Keep principal repayment separate.
-/
namespace Talmud.TerumaThresholdRetraction
open Catalog

def test (v : Person) (a z b p : Nat) := p≤b ∧ (v=«abba-shaul» ∨ v=«rav-pappa» ∧ z≤a)

theorem criterion (a z b p : Nat) :
    test «abba-shaul» a z b p ∧ ¬test «rav-pappa» a z b p ↔ a<z ∧ p≤b := by
  simp [test,«rav-pappa»,«abba-shaul»] at * <;> grind

theorem boundary (a z b p k : Nat) (h : test «abba-shaul» a z b p) :
    test «rav-pappa» (a+k) z b p ↔ z-a≤k := by
  simp [test,«rav-pappa»,«abba-shaul»] at * <;> grind

end Talmud.TerumaThresholdRetraction
