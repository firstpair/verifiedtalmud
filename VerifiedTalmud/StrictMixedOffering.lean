import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:2:10. Rabbi Shimon applies the stricter consumption rules to each of two offerings whose identities are lost.
MODEL: Represent their admissible times by half-open intervals with common start. This tests the restrictive policy without deciding the objection about causing invalidation.
-/
namespace Talmud.StrictMixedOffering
open Catalog

def test (v : Person) (a b x y : Nat) := v=«shimon-bar-yochai» ∧ (x<a ∧ x<b ∧ y<a ∧ y<b)

theorem criterion (a b x y : Nat) :
    test «shimon-bar-yochai» a b x y ↔ max x y < min a b := by
  simp [test] at * <;> grind

theorem boundary (a b x : Nat) :
    test «shimon-bar-yochai» b b x x ∧ ¬test «shimon-bar-yochai» a b x x ↔ a≤x ∧ x<b := by
  simp [test] at * <;> grind

end Talmud.StrictMixedOffering
