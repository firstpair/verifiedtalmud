import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 5b:11-12. The attempt to explain Rabbi Shimon’s two bulls tests one tribal offering per participating tribe plus one for the high court.
MODEL: Conditional reconstruction of the attempted explanation, not the conclusion after the objection concerning the first tanna.
-/
namespace Talmud.TribalOfferingReconstruction
open Catalog

def test (v : Person) (g : Prop) (n b : Nat) := v=«shimon-bar-yochai» ∧ (g ∧ 1≤n ∧ b=n+1)

theorem criterion (g : Prop) (n : Nat) :
    test «shimon-bar-yochai» g n 2 ↔ g ∧ n=1 := by
  simp [test] at * <;> grind

theorem boundary (n b : Nat) (h : test «shimon-bar-yochai» True n b) :
    (7≤n ↔ 8≤b) ∧ (n=7 → b-2=6) := by
  simp [test] at * <;> grind

end Talmud.TribalOfferingReconstruction
