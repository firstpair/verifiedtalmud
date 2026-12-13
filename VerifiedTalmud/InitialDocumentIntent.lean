import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 3:1:5. The analogy to Rabbi Shimon’s artisans requires designation from the outset for a divorce document.
MODEL: Test only the initial-designation ground against a proposed retroactive assignment at delivery.
-/
namespace Talmud.InitialDocumentIntent
open Catalog

def test (v : Person) (r : Prop) (w d t : Nat) := v=«shimon-bar-yochai» ∧ (w≤d ∧ (t≤w ∨ r ∧ t≤d))

theorem criterion (w d t : Nat) :
    test «shimon-bar-yochai» True w d t ∧ ¬test «shimon-bar-yochai» False w d t ↔ w<t ∧ t≤d := by
  simp [test] at * <;> grind

theorem boundary (w d t k : Nat) (h : test «shimon-bar-yochai» True w d t) :
    test «shimon-bar-yochai» False w (d+k) t ↔ t≤w := by
  simp [test] at * <;> grind

end Talmud.InitialDocumentIntent
