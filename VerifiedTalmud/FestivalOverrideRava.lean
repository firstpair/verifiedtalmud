import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 133a:9-12. Rava limits the Festival license by excluding preparations and a delayed rite that might otherwise enter by inference.
MODEL: Consider only direct food preparation or the proposed ritual override, with ancillary preparations excluded. Hold all independent permissions aside and assume the rite is due on time exactly when t.
-/
namespace Talmud.FestivalOverrideRava
open Catalog

def test (v : Person) (f p r t : Prop) := v=«rava» ∧ ((f ∧ ¬p) ∨ (r ∧ t))

theorem criterion (f p r : Prop) :
    test «rava» f p r True ∧ ¬test «rava» f p r False ↔ r ∧ (¬f ∨ p) := by
  simp [test] at * <;> grind

theorem boundary (f r t : Prop) :
    test «rava» f False r t ∧ ¬test «rava» f True r t ↔ f ∧ (¬r ∨ ¬t) := by
  simp [test] at * <;> grind

end Talmud.FestivalOverrideRava
