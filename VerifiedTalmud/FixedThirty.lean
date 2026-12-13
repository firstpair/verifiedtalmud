import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 42b:10-13. Rabbi Akiva challenges the argument from an allegedly more lenient fixed payment by considering lower values.
MODEL: Compare the fixed and assessed payments in sela under the liability premise. Do not infer an award in the exempt case.
-/
namespace Talmud.FixedThirty
open Catalog

def test (v : Person) (value : Nat) := if v=«rabbi-akiva» then 30 else value

theorem reversal (x y : Nat) :
    x<test «rabbi-akiva» x ∧ test «rabbi-akiva» y<y ↔ x≤29 ∧ 31≤y := by
  simp [test] at * <;> omega

theorem balance (x y : Nat) (h : x≤30) (k : 30≤y) :
    test «rabbi-akiva» x-x=y-test «rabbi-akiva» y ↔ x+y=60 := by
  simp [test] at * <;> omega

end Talmud.FixedThirty
