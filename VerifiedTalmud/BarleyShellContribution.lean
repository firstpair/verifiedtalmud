import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 70b:6-9. Rava’s combination of edible material is qualified in the discussion by the difference between moist and dry barley.
MODEL: Use common units for edible base b, attached shell s and positive target k. Consider only the disputed contribution of the shell, treating it as included when moist in the concluding reconciliation.
-/
namespace Talmud.BarleyShellContribution
open Catalog

def test (v : Person) (m : Prop) (b s k : Nat) := v=«rava» ∧ (0<k ∧ (b≥k ∨ m ∧ b+s≥k))

theorem criterion (b s k : Nat) :
    test «rava» True b s k ∧ ¬test «rava» False b s k ↔ b<k ∧ k-b≤s := by
  simp [test] at * <;> omega

theorem boundary (b s k : Nat) (q : test «rava» True b s k) :
    test «rava» False (b+(k-b)) s k ∧ k-b≤s := by
  simp [test] at * <;> omega

end Talmud.BarleyShellContribution
