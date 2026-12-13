import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 42a:1-2. Rabbi Yoḥanan reports two alternatives for the heifer strip without assigning either weight to a specific side.
MODEL: Use the English conversion of one shekel to two zuz, leaving the order of attribution open.
-/
namespace Talmud.CrimsonAlternatives
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yochanan-b-napacha» ∧ ((a=2 ∧ b=10) ∨ (a=10 ∧ b=2))

theorem invariants (a b : Nat) (h : test «rabbi-yochanan-b-napacha» a b) :
    a+b=12 ∧ max a b=5*min a b ∧ a≠8 ∧ b≠8 := by
  simp [test] at * <;> omega

theorem inverse (a b : Nat) :
    test «rabbi-yochanan-b-napacha» a b ↔ a+b=12 ∧ max a b-min a b=8 := by
  simp [test] at * <;> omega

end Talmud.CrimsonAlternatives
