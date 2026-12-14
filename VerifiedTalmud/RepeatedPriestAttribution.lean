import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 59b:16-17. The response reconciles Abaye’s replacement reader with Rabbi Yohanan’s objection to successive priests.
MODEL: Assume the first reader is a priest. Track whether the proposed second priest is the same person and whether a Levite is present.
-/
namespace Talmud.RepeatedPriestAttribution
open Catalog

def test (v w : Person) (l p s : Prop) := v=«abaye» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬l ∧ p ∧ ¬(p ∧ ¬s))

theorem criterion (l p : Prop) :
    test «abaye» «rabbi-yochanan-b-napacha» l p True ∧ ¬test «abaye» «rabbi-yochanan-b-napacha» l p False ↔ ¬l ∧ p := by
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (l p s : Prop) (q : test «abaye» «rabbi-yochanan-b-napacha» l p s) :
    ¬test «abaye» «rabbi-yochanan-b-napacha» True p s ∧ ¬test «abaye» «rabbi-yochanan-b-napacha» l (¬p) s ∧ s := by
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RepeatedPriestAttribution
