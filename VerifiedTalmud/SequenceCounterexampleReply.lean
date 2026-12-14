import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 70a:23. Abaye’s sequence claim is challenged by an exceptional case.
MODEL: Test the report as a historical argument only. If the severe outcome is reported, require either the specified sequence or the exceptional prior condition suggested in reply. No clinical inference.
-/
namespace Talmud.SequenceCounterexampleReply
open Catalog

def test (v : Person) (s x e : Prop) := v=«abaye» ∧ ((e → s ∨ x))

theorem criterion (s x e : Prop) (h : test «abaye» s x e) (r : e) (q : ¬s) :
    x ∧ ¬test «abaye» s False e := by
  simp [test] at * <;> grind

theorem boundary (s e : Prop) :
    test «abaye» s True e ∧ ¬test «abaye» s False e ↔ e ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.SequenceCounterexampleReply
