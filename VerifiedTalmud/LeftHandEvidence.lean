import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 48b:2-4. Rav Sheshet cites the spoon rather than the leg for left-hand carrying. The Gemara explains the possible distinction.
MODEL: Compare a rule restricting permission to nonessential carrying against a general rule. Assume the spoon represents indispensable carrying.
-/
namespace Talmud.LeftHandEvidence
open Catalog

def test (v : Person) (restricted essential : Prop) := v=«rav-sheshet» ∧ (restricted → ¬essential)

theorem diagnostic (e : Prop) :
    (test «rav-sheshet» False e ∧ ¬test «rav-sheshet» True e) ↔ e := by
  simp [test] at * <;> grind

theorem inference (r e : Prop) (h : test «rav-sheshet» r e) :
    (test «rav-sheshet» r True ↔ ¬r) ∧ (e → ¬r) := by
  simp [test] at * <;> grind

end Talmud.LeftHandEvidence
