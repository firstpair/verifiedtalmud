import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 32a:12-13. Rabbi Yose uses the relationship that attached first in the two reverse-order examples.
MODEL: Model priority by strictly different attachment times. Compare with a fixed preference for one category without identifying the graver one.
-/
namespace Talmud.FirstRelationshipPriority
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yose-b-chalafta» ∧ (a<b)

theorem criterion (a b : Nat) (h : a≠b) :
    (test «rabbi-yose-b-chalafta» a b ↔ ¬test «rabbi-yose-b-chalafta» b a) ∧ ¬(test «rabbi-yose-b-chalafta» a b ↔ test «rabbi-yose-b-chalafta» b a) := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (h : test «rabbi-yose-b-chalafta» a b) :
    test «rabbi-yose-b-chalafta» b (a+k) ↔ b-a<k := by
  simp [test] at * <;> grind

end Talmud.FirstRelationshipPriority
