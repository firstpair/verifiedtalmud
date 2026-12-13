import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 61a:14. Rabbi Abbahu reconciles two with one by distinguishing initial intention from creation.
MODEL: Test the numerical reconciliation, treating references as potentially assigned to either stage.
-/
namespace Talmud.CreationNumerals
open Catalog

def test (v : Person) (planned : Prop) (n : Nat) := v=«rabbi-abahu» ∧ ((planned ∧ n=2) ∨ (¬planned ∧ n=1))

theorem distinct (p : Prop) :
    ¬(test «rabbi-abahu» p 1 ∧ test «rabbi-abahu» p 2) := by
  simp [test] at * <;> grind

theorem identify (p q : Prop) :
    (test «rabbi-abahu» p 2 ∧ test «rabbi-abahu» q 1) ↔ p ∧ ¬q := by
  simp [test] at * <;> grind

end Talmud.CreationNumerals
