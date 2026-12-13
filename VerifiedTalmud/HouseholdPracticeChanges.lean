import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 61a:11. Rava distinguishes presence for making the bed, while Shmuel’s household changes the manner of serving the cup.
MODEL: Compare compliance with the two reported practices independently. Model a changed manner for the cup, not any claim that one specific change is mandatory.
-/
namespace Talmud.HouseholdPracticeChanges
open Catalog

def test (v w : Person) (b p c : Prop) := v=«rava» ∧ w=«shmuel-(amora)» ∧ ((b → ¬p) ∧ c)

theorem criterion (b p : Prop) :
    test «rava» «shmuel-(amora)» b p True ∧ ¬test «rava» «shmuel-(amora)» b p False ↔ ¬b ∨ ¬p := by
  simp [test,«rava»,«shmuel-(amora)»] at * <;> grind

theorem boundary (b c : Prop) :
    test «rava» «shmuel-(amora)» b False c ∧ ¬test «rava» «shmuel-(amora)» b True c ↔ b ∧ c := by
  simp [test,«rava»,«shmuel-(amora)»] at * <;> grind

end Talmud.HouseholdPracticeChanges
