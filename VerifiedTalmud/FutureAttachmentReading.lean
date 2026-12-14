import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 3b:3-4. The response reads Rabbi Yose’s conversion language as attachment rather than formal acceptance.
MODEL: Test whether the report survives a refusal to accept in the period described. Attachment and formal admission are distinguished.
-/
namespace Talmud.FutureAttachmentReading
open Catalog

def test (v : Person) (e a f : Prop) := v=«rabbi-yose-b-chalafta» ∧ (¬f ∧ ((e ∧ a) ∨ (¬e ∧ f)))

theorem criterion (a f : Prop) :
    test «rabbi-yose-b-chalafta» True a f ∧ ¬test «rabbi-yose-b-chalafta» False a f ↔ a ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (e a f : Prop) (q : test «rabbi-yose-b-chalafta» e a f) :
    e ∧ ¬test «rabbi-yose-b-chalafta» e False f ∧ ¬test «rabbi-yose-b-chalafta» e a True := by
  simp [test] at * <;> grind

end Talmud.FutureAttachmentReading
