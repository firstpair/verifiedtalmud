import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 115a:11-12. Rabbi’s permission after the shipwreck is challenged as proof from a single witness. The reply adds recovery of the bodies.
MODEL: Hold witness grouping fixed and compare sinking alone with a stronger account. Recovery is a proposed necessity here, not a sufficiency rule.
-/
namespace Talmud.SeaEvidence
open Catalog

def test (v : Person) (permitted recovered : Prop) := v=«rabi» ∧ (permitted → recovered)

theorem inference (p r : Prop) (h : test «rabi» p r) (k : p) :
    r ∧ ¬test «rabi» p False := by
  simp [test] at * <;> grind

theorem converse :
    test «rabi» False True ∧ test «rabi» True True := by
  simp [test] at * <;> grind

end Talmud.SeaEvidence
