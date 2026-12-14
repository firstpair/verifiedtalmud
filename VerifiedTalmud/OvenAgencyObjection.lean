import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 4a:7-9. Rav Sheshet challenges third-party intervention and Rav Ashi moves to a deliberate act by the original actor.
MODEL: Compare clearance of the agency objection alone with the reconstructed deliberate and timely intervention. The first is a necessary screen rather than a grant of permission.
-/
namespace Talmud.OvenAgencyObjection
open Catalog

def test (v : Person) (i d t : Prop) := i ∧ (v=«rav-sheshet» ∨ v=«rav-ashi» ∧ d ∧ t)

theorem criterion (i d t : Prop) :
    test «rav-sheshet» i d t ∧ ¬test «rav-ashi» i d t ↔ i ∧ (¬d ∨ ¬t) := by
  simp [test,«rav-sheshet»,«rav-ashi»] at * <;> grind

theorem boundary (i d t : Prop) (h : test «rav-ashi» i d t) :
    ¬test «rav-sheshet» (¬i) d t ∧ test «rav-sheshet» i d (¬t) ∧ ¬test «rav-ashi» i d (¬t) := by
  simp [test,«rav-sheshet»,«rav-ashi»] at * <;> grind

end Talmud.OvenAgencyObjection
