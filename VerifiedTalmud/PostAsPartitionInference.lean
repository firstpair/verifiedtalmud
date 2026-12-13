import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 12b:5-8. Rabbah treats the post as a partition and Rava treats it as a marker, distinguishing already closed alleys in his reply.
MODEL: Compare the partition ground for transfer liability. Hold other requirements fixed and let an existing enclosure suffice independently of the post.
-/
namespace Talmud.PostAsPartitionInference
open Catalog

def test (v : Person) (c p : Prop) := c ∨ v=«rabbah-b-nachmani» ∧ p

theorem criterion (c p : Prop) :
    test «rabbah-b-nachmani» c p ∧ ¬test «rava» c p ↔ ¬c ∧ p := by
  simp [test,«rabbah-b-nachmani»,«rava»] at * <;> grind

theorem boundary (c p : Prop) :
    test «rabbah-b-nachmani» c False ↔ test «rava» c p ∧ (¬p → c) := by
  simp [test,«rabbah-b-nachmani»,«rava»] at * <;> grind

end Talmud.PostAsPartitionInference
