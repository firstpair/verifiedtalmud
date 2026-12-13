import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 4b:24-25. Rav Pappa accounts for the cow’s head by independent marketability.
MODEL: Compare valuing one part with valuing the entire animal on additive values. Do not extend the explanation to every partnership.
-/
namespace Talmud.IndependentSale
open Catalog

def test (v : Person) (part rest : Nat) := if v=«rav-pappa» then part else part+rest

theorem gap (p r : Nat) :
    p+r-test «rav-pappa» p r=r := by
  simp [test] at * <;> omega

theorem identification (p q r s : Nat) (h : p+r=q+s) :
    test «rav-pappa» p r=test «rav-pappa» q s ↔ r=s := by
  simp [test] at * <;> omega

end Talmud.IndependentSale
