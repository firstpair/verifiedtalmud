import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 112b:4. Ravin’s report and the inference from Rabbi Yohanan’s explanation raise conflicting attributions concerning Rabbi Yehuda.
MODEL: Keep Rav’s support fixed. The direct report denies support by Rabbi Yohanan, while the other line infers support if explaining entails endorsement. A flag selects that inference.
-/
namespace Talmud.SandalReportConflict
open Catalog

def test (v w : Person) (r y e : Prop) := v=«rav» ∧ w=«rabbi-yochanan-b-napacha» ∧ (r ∧ (e → y))

theorem criterion (r y : Prop) (h : test «rav» «rabbi-yochanan-b-napacha» r y True) :
    y ∧ ¬test «rav» «rabbi-yochanan-b-napacha» r False True := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (r e : Prop) :
    test «rav» «rabbi-yochanan-b-napacha» r False e ↔ r ∧ ¬e := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SandalReportConflict
