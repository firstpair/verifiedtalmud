import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 15a:9. Rabbi Yohanan HaSandlar’s distinction between the actor and others challenges the unrestricted reading.
MODEL: For the comparison after Sabbath in the case discussed, encode the recipient distinction against equal eligibility. No conclusion about intentional cases beyond this comparison.
-/
namespace Talmud.SandlarRecipientObjection
open Catalog

def test (v : Person) (b o : Prop) := v=«rabbi-yohanan-hasandlar» ∧ ((¬b ∨ o))

theorem criterion (o : Prop) :
    test «rabbi-yohanan-hasandlar» False o ∧ ¬test «rabbi-yohanan-hasandlar» True o ↔ ¬o := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) :
    test «rabbi-yohanan-hasandlar» b True ∧ test «rabbi-yohanan-hasandlar» b False ↔ ¬b := by
  simp [test] at * <;> grind

end Talmud.SandlarRecipientObjection
