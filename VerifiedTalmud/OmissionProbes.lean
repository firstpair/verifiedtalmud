import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 5a:1-5. Rav Yosef proposes laying hands as the test case and Rav Naḥman bar Yitzḥak proposes waving.
MODEL: The strict rule invalidates on the selected omission, the alternative does not. Each probe is considered in isolation.
-/
namespace Talmud.OmissionProbes
open Catalog

def test (v : Person) (hands waving strict : Prop) := strict ∧ ((v=«rav-yosef-b-chiyya» ∧ ¬hands) ∨ (v=«rav-nahman-b-yitzhak» ∧ ¬waving))

theorem complement (h w : Prop) :
    (test «rav-yosef-b-chiyya» h w True ↔ test «rav-nahman-b-yitzhak» h w True) ↔ (h ↔ w) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem discriminate (h w s : Prop) (k : ¬h ∨ ¬w) :
    ¬test «rav-yosef-b-chiyya» h w s ∧ ¬test «rav-nahman-b-yitzhak» h w s ↔ ¬s := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.OmissionProbes
