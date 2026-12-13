import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 173b:13-15. Ameimar ties the guarantee to contingent commitment and Rav Ashi invokes trust to explain daily practice.
MODEL: Compare the proposed equivalence with the additional sufficiency of trust-induced resolve. Do not assume that trust is necessary.
-/
namespace Talmud.GuarantorTrustRationale
open Catalog

def test (v : Person) (a g r : Prop) := v=«amemar» ∧ (a ↔ g) ∨ v=«rav-ashi» ∧ (r → g)

theorem criterion (a r : Prop) :
    (¬test «amemar» a True r ∧ test «rav-ashi» a True r) ↔ ¬a := by
  simp [test,«amemar»,«rav-ashi»] at * <;> grind

theorem boundary (a g : Prop) (h : test «amemar» a g True) (q : test «rav-ashi» a g True) :
    a ∧ g := by
  simp [test,«amemar»,«rav-ashi»] at * <;> grind

end Talmud.GuarantorTrustRationale
