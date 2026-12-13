import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 129b:13-14. Rabbi Yehoshua objects to inferring exclusion from the weaker case and illustrates with Minor Passover.
MODEL: Test a pair of ordered arguments, assuming extension from the weaker to the stronger in each.
-/
namespace Talmud.HierarchyOfImpurity
open Catalog

def test (v : Person) (limb corpse minor major : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ (limb → corpse) ∧ (minor → major)

theorem criterion (a b c d : Prop) :
    (test «rabbi-yehoshua-b-hananyah» a b c d ∧ a ∧ c) ↔ a ∧ b ∧ c ∧ d := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rabbi-yehoshua-b-hananyah» a b c d) (k : ¬(b ∧ d)) :
    ¬a ∨ ¬c := by
  simp [test] at * <;> grind

end Talmud.HierarchyOfImpurity
