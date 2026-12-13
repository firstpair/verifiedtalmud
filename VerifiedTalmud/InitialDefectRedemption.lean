import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 33b:6-8. An objection tests Rabbi Yohanan’s initial-blemish account against redemption even after death.
MODEL: Let b and c denote permanent blemish and consecration times. Compare redemption for prior defects against a hypothetical universal standing requirement defeated by death d. No decision for later defects.
-/
namespace Talmud.InitialDefectRedemption
open Catalog

def test (v : Person) (r d : Prop) (b c : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (b<c ∧ (r → ¬d))

theorem criterion (d : Prop) (b c : Nat) :
    test «rabbi-yochanan-b-napacha» False d b c ∧ ¬test «rabbi-yochanan-b-napacha» True d b c ↔ b<c ∧ d := by
  simp [test] at * <;> grind

theorem boundary (b c j : Nat) (h : test «rabbi-yochanan-b-napacha» False True b c) :
    test «rabbi-yochanan-b-napacha» False True (b+j) c ↔ j<c-b := by
  simp [test] at * <;> omega

end Talmud.InitialDefectRedemption
