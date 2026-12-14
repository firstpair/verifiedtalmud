import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 23a:4-7. Rav Ashi’s reversed rulings distinguish affirmative testimony from non-observation in the same courtyard.
MODEL: Hold both pairs of witnesses and the prior caution fixed. In the explanatory model p allows a private event and n means treating non-observation as effective rebuttal. Track departure from a later marriage for betrothal versus divorce.
-/
namespace Talmud.CourtyardNonObservation
open Catalog

def test (v : Person) (b p n l : Prop) := v=«rav-ashi» ∧ ((p → ¬n) ∧ (¬n → (l ↔ b)))

theorem criterion (b p n l : Prop) (h : test «rav-ashi» b p n l) (q : p) :
    (l ↔ b) ∧ ¬test «rav-ashi» (¬b) p n l := by
  simp [test] at * <;> grind

theorem boundary (b p n l : Prop) (h : test «rav-ashi» b p n l) (q : ¬(l ↔ b)) :
    n ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.CourtyardNonObservation
