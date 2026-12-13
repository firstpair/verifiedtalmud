import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 13b:12-13. Rav Sheshet son of Rav Idi challenges the comparison of tithing completion with Sabbath liability.
MODEL: For melons and gourds the processing threshold is removal of the blossom or heaping if left untrimmed. For onions use heaping alone. When comparing the two classes, the trimming flag refers only to the melons or gourds. The Sabbath exemption used in the challenge is for heaping alone. Test when that act first brings the produce to the tithe threshold.
-/
namespace Talmud.TithePileCounterexample
open Catalog

def test (v : Person) (m p b : Prop) := v=«rav-sheshet-b-rav-idi» ∧ (p ∧ ¬(m ∧ b))

theorem criterion (m p b : Prop) :
    test «rav-sheshet-b-rav-idi» m p b ∧ ¬test «rav-sheshet-b-rav-idi» True p b ↔ p ∧ ¬m ∧ b := by
  simp [test] at * <;> grind

theorem boundary (m p b : Prop) :
    test «rav-sheshet-b-rav-idi» m p False ∧ ¬test «rav-sheshet-b-rav-idi» m p b ↔ m ∧ p ∧ b := by
  simp [test] at * <;> grind

end Talmud.TithePileCounterexample
