import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 78b:10-13. Rabbi Nehemiah gives effect to the favorable intermediate assessment even after a subsequent reversal.
MODEL: Track exemption alone. Start with the first favorable finding if any, allow an intermediate favorable reassessment after an adverse one, and distinguish final recovery from the court’s earlier findings.
-/
namespace Talmud.IntermediateVerdictFinality
open Catalog

def test (v : Person) (i m r : Prop) := v=«rabbi-nehemiyah» ∧ (i ∨ m ∨ r)

theorem criterion (i m r : Prop) :
    test «rabbi-nehemiyah» i m r ∧ ¬(i ∨ r) ↔ ¬i ∧ m ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (i m : Prop) :
    (test «rabbi-nehemiyah» i m True ↔ test «rabbi-nehemiyah» i m False) ↔ i ∨ m := by
  simp [test] at * <;> grind

end Talmud.IntermediateVerdictFinality
