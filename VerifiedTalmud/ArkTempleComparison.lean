import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 7a:14-15. Rav Huna contrasts the nine-handbreadth Ark plus its cover with the thirty-cubit height of Solomon’s Temple in an analogy about closeness.
MODEL: Compare heights alone under an arbitrary positive whole number of handbreadths per cubit. Test a physical minimum-height interpretation of adequacy.
-/
namespace Talmud.ArkTempleComparison
open Catalog

def test (v : Person) (unit need : Nat) (temple : Prop) := v=«rav-huna» ∧ ((temple → need≤30*unit) ∧ (¬temple → need≤9+1))

theorem criterion (u n : Nat) (h : 0<u) (k : test «rav-huna» u n False) :
    test «rav-huna» u n True ∧ 20≤30*u-n := by
  simp [test] at * <;> grind

theorem boundary (u n : Nat) :
    test «rav-huna» u n True ∧ ¬test «rav-huna» u n False ↔ 10<n ∧ n≤30*u := by
  simp [test] at * <;> grind

end Talmud.ArkTempleComparison
