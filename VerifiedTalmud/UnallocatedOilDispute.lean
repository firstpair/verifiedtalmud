import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 26a:8. Sumakhos and the first tanna agree on fish oil but differ on the case reported by Rav Berona.
MODEL: Keep the direction of the mixed-fat dispute open, using a flag for assignment of permission to Sumakhos. Compare the two test fuels only.
-/
namespace Talmud.UnallocatedOilDispute
open Catalog

def test (v w : Person) (f s t : Prop) := v=«sumkhos» ∧ w=«rav-berona» ∧ (f ∨ (s ↔ t))

theorem criterion (f t : Prop) :
    (test «sumkhos» «rav-berona» f True t ↔ test «sumkhos» «rav-berona» f False t) ↔ f := by
  simp [test,«sumkhos»,«rav-berona»] at * <;> grind

theorem boundary (f s t : Prop) (h : test «sumkhos» «rav-berona» f s t) (q : ¬f) :
    ¬test «sumkhos» «rav-berona» f (¬s) t ∧ test «sumkhos» «rav-berona» f (¬s) (¬t) := by
  simp [test,«sumkhos»,«rav-berona»] at * <;> grind

end Talmud.UnallocatedOilDispute
