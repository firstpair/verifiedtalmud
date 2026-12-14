import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 67a:8-10. The first reading assigns the opening to Rabbi Shimon whereas an additive reading can assign both clauses to the Rabbis.
MODEL: Use the stated alternatives with the closing fixed to the Rabbis. Ask when a single attribution survives given the proposed additive explanation.
-/
namespace Talmud.OpeningClauseAttribution
open Catalog

def test (v : Person) (s o a : Prop) := v=«shimon-bar-yochai» ∧ (¬s ∧ ((o ∧ ¬a) ∨ (¬o ∧ a)))

theorem criterion (s o : Prop) :
    test «shimon-bar-yochai» s o True ∧ ¬test «shimon-bar-yochai» s o False ↔ ¬s ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (s o a : Prop) (q : test «shimon-bar-yochai» s o a) :
    (s ↔ o) ↔ a := by
  simp [test] at * <;> grind

end Talmud.OpeningClauseAttribution
