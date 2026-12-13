import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 15a:5. Rabbi Yohanan the Sandalmaker distinguishes others from the cook after inadvertent Sabbath cooking.
MODEL: Track permission under this teaching using intentionality, identity as cook and whether Sabbath has ended. No choice among competing authorities is inferred.
-/
namespace Talmud.SabbathCookingConditions
open Catalog

def test (v : Person) (i c a : Prop) := v=«rabbi-yohanan-hasandlar» ∧ (¬i ∧ ¬c ∧ a)

theorem criterion (i c a : Prop) :
    test «rabbi-yohanan-hasandlar» i c True ∧ ¬test «rabbi-yohanan-hasandlar» i c a ↔ ¬i ∧ ¬c ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (i c a : Prop) (q : ¬test «rabbi-yohanan-hasandlar» i c a) :
    test «rabbi-yohanan-hasandlar» i False a ↔ c ∧ ¬i ∧ a := by
  simp [test] at * <;> grind

end Talmud.SabbathCookingConditions
