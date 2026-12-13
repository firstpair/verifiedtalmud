import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 6b:6. Access by wild animals in the field sets the limit on feeding domestic animals at home.
MODEL: Use a first unavailable time, with no replenishment in the modeled interval. Test the stated time condition only.
-/
namespace Talmud.FieldDepletionCutoff
open Catalog

def test (e t : Nat) := t<e

theorem criterion (e x t : Nat) :
    test e x ∧ ¬test e t ↔ x<e ∧ e≤t := by
  simp [test] at * <;> grind

theorem boundary (e t k : Nat) (h : test e t) :
    test e (t+k) ↔ k<e-t := by
  simp [test] at * <;> grind

end Talmud.FieldDepletionCutoff
