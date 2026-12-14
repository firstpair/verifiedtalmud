import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 15a:12. Abaye treats the side post as a partition and Rava as a marker.
MODEL: Assume other requisites met. Distinguish side posts from ordinary partitions, varying purposeful construction.
-/
namespace Talmud.SpontaneousPostRoles
open Catalog

def test (v : Person) (p m : Prop) := (v=«abaye» ∨ v=«rava» ∧ (¬p ∨ m))

theorem criterion (p m : Prop) :
    test «abaye» p m ∧ ¬test «rava» p m ↔ p ∧ ¬m := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (p m : Prop) :
    ¬(test «rava» p m ↔ test «rava» (¬p) m) ↔ ¬m := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.SpontaneousPostRoles
