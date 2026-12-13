import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 16a:21-24. Rabbi Shimon excludes communal cases for three explicit categories and extends that restriction to two others by analogy.
MODEL: Count communal exceptions admitted among the last two. Compare direct exclusions alone with the additional uniformity premise. This tests the logical contribution of the analogy.
-/
namespace Talmud.CommunalOfferingInference
open Catalog

def test (v : Person) (explicit unsettled : Nat) (uniform : Prop) := v=«shimon-bar-yochai» ∧ explicit=0 ∧ unsettled≤2 ∧ (uniform → unsettled=explicit)

theorem criterion (e u : Nat) :
    test «shimon-bar-yochai» e u False ∧ ¬test «shimon-bar-yochai» e u True ↔ e=0 ∧ (u=1 ∨ u=2) := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) :
    (∀ e u, test «shimon-bar-yochai» e u b → e+u=0) ↔ b := by
  constructor
  · intro h
    by_cases k : b
    · exact k
    · have q := h 0 1 (by simp [test,k])
      omega
  · intro h e u k
    simp [test,h] at k <;> omega

end Talmud.CommunalOfferingInference
