import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:3:7. Rabbi Shimon rejects a vineyard below four cubits while the Sages disregard intermediate plants.
MODEL: Test an equally spaced triple against this spacing condition alone. Do not carry it over to burials.
-/
namespace Talmud.VineyardMiddleOmission
open Catalog

def test (v : Person) (x : Nat) := v=«shimon-bar-yochai» ∧ (4≤x)

theorem criterion (x : Nat) :
    test «shimon-bar-yochai» (x+x) ∧ ¬test «shimon-bar-yochai» x ↔ 2≤x ∧ x<4 := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (_h : ¬test «shimon-bar-yochai» x) :
    test «shimon-bar-yochai» (x+y) ↔ 4-x≤y := by
  simp [test] at * <;> grind

end Talmud.VineyardMiddleOmission
