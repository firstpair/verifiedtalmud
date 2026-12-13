import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 22a:5-6. Rabbi Shimon distinguishes explicit identification with the first woman from saying and I after her vow.
MODEL: Compare the second vow’s survival assuming both initially bound and only the first husband acts.
-/
namespace Talmud.DependentDeclarations
open Catalog

def test (v : Person) (linked annulled : Prop) := ¬annulled ∨ ¬linked ∨ v≠«shimon-bar-yochai»

theorem difference (a : Prop) :
    (test «shimon-bar-yochai» False a ∧ ¬test «shimon-bar-yochai» True a) ↔ a := by
  simp [test] at * <;> grind

theorem reconstruct (l a : Prop) (h : ¬test «shimon-bar-yochai» l a) :
    test «shimon-bar-yochai» (¬l) a ∧ test «shimon-bar-yochai» l (¬a) := by
  simp [test] at * <;> grind

end Talmud.DependentDeclarations
