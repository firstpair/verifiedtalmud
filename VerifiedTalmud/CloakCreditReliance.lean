import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 115a:22-24. Rabbi Abbahu accepts the objection that the second loan need not rest on the cloak.
MODEL: The first four dinars are old debt. For the second four compare repayment when supported by the cloak with the alternative of renewed personal credit. Count only recovery from the owner.
-/
namespace Talmud.CloakCreditReliance
open Catalog

def test (v : Person) (d : Prop) (x : Nat) := v=«rabbi-abahu» ∧ (((d ∧ x=4) ∨ (¬d ∧ x=0)))

theorem criterion (d : Prop) (x : Nat) (h : test «rabbi-abahu» d x) :
    (8-x=8 ↔ ¬d) ∧ (8-x=4 ↔ d) := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (x : Nat) (h : test «rabbi-abahu» d x) :
    ¬test «rabbi-abahu» (¬d) x ∧ x≤4 := by
  simp [test] at * <;> grind

end Talmud.CloakCreditReliance
