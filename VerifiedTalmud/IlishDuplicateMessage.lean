import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 45a:19-20. Rav Ilish rejects the raven’s signal but takes the dove’s matching call seriously.
MODEL: Analyze the two recorded judgments under a hypothetical policy responding only to the text of a message. Compare that with allowing different trust in the senders.
-/
namespace Talmud.IlishDuplicateMessage
open Catalog

def test (v : Person) (a b : Prop) := v=«rav-ilish» ∧ (¬a ∧ b)

theorem criterion (a : Prop) :
    ¬test «rav-ilish» a a ∧ (test «rav-ilish» a True ↔ ¬a) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rav-ilish» a b ∧ ¬test «rav-ilish» b a ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

end Talmud.IlishDuplicateMessage
