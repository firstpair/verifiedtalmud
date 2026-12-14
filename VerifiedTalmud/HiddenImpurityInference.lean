import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 126a:8-9. The proposed inference about Rabbi Yose depends on which opening his ruling addresses.
MODEL: Given reported impurity and a location inside the boundary, compare ordinary passage through an adequate opening with the disputed hidden-source route.
-/
namespace Talmud.HiddenImpurityInference
open Catalog

def test (v : Person) (o h z : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((z ↔ o ∨ h))

theorem criterion (o h z : Prop) (q : test «rabbi-yose-b-chalafta» o h z) (p : z) :
    (¬o → h) ∧ (¬h → o) := by
  simp [test] at * <;> grind

theorem boundary (o z : Prop) :
    test «rabbi-yose-b-chalafta» o True z ∧ test «rabbi-yose-b-chalafta» o False z ↔ o ∧ z := by
  simp [test] at * <;> grind

end Talmud.HiddenImpurityInference
