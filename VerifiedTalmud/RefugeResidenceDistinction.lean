import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 12a:6-7. Abaye separates protection and residence, and Rav Sheshet finds practical relevance in tunnels.
MODEL: For a residence request compare ordinary feasibility alone with the added residence verse. Within the compared locations assume residence otherwise feasible in town and physically feasible in a tunnel outside it. Both places offer protection.
-/
namespace Talmud.RefugeResidenceDistinction
open Catalog

def test (v w : Person) (e r i t : Prop) := v=«abaye» ∧ w=«rav-sheshet» ∧ (r → (i ∨ t) ∧ (e → i))

theorem criterion (i t : Prop) :
    test «abaye» «rav-sheshet» False True i t ∧ ¬test «abaye» «rav-sheshet» True True i t ↔ ¬i ∧ t := by
  simp [test,«abaye»,«rav-sheshet»] at * <;> grind

theorem boundary (i t : Prop) :
    test «abaye» «rav-sheshet» True False i t ∧ ¬test «abaye» «rav-sheshet» True True i t ↔ ¬i := by
  simp [test,«abaye»,«rav-sheshet»] at * <;> grind

end Talmud.RefugeResidenceDistinction
