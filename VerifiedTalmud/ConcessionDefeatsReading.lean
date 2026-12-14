import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 7b:16-18. The closing concession challenges the retrospective reading of the opening dispute.
MODEL: Compare two mutually exclusive loci of disagreement, permission in advance and permission after the event. A retrospective disagreement requires opposing retrospective decisions. The first school accepts the latter permission.
-/
namespace Talmud.ConcessionDefeatsReading
open Catalog

def test (a r b : Prop) := (a ↔ ¬r) ∧ (r ↔ ¬b)

theorem criterion (a r b : Prop) (h : test a r b) (p : b) :
    a ∧ ¬r ∧ ¬test False r b := by
  simp [test] at * <;> grind

theorem boundary (a r : Prop) :
    test a r False ↔ ¬a ∧ r := by
  simp [test] at * <;> grind

end Talmud.ConcessionDefeatsReading
