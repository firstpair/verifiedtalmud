import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 57a:3-6. Abaye requires an analogy within marriage. Rava objects that the earlier wife already ate while the bond persisted.
MODEL: Compare two objections to treating a precedent as evidence for new entitlement. Use only these objections.
-/
namespace Talmud.PriorEntitlement
open Catalog

def test (v : Person) (marital already ongoing : Prop) := (v=«abaye» ∧ marital) ∨ (v=«rava» ∧ ¬(already ∧ ongoing))

theorem criterion (m a o : Prop) :
    test «abaye» m a o ∧ ¬test «rava» m a o ↔ m ∧ a ∧ o := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (m a o : Prop) :
    test «rava» m a o ∧ ¬test «abaye» m a o ↔ ¬m ∧ (¬a ∨ ¬o) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.PriorEntitlement
