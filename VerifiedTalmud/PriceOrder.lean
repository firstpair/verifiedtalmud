import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 105b:3-5. Rav Huna reports the school of Rav’s reversed price expressions.
MODEL: Choose the last amount in common copper units. One istera counts as ninety-six.
-/
namespace Talmud.PriceOrder
open Catalog

def test (v : Person) (first last : Nat) := if v=«rav-huna» then last else first

theorem reverse (a b : Nat) :
    test «rav-huna» a b=test «rav-huna» b a ↔ a=b := by
  simp [test] at * <;> omega

theorem lots (n : Nat) :
    n*test «rav-huna» 96 100-n*test «rav-huna» 100 96=4*n := by
  simp [test]; omega

end Talmud.PriceOrder
