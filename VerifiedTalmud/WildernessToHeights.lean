import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 54a:22-24. Rava answers Rav Yosef with the progression from humility to gift, inheritance and elevation.
MODEL: Model the three forward implications in the homily. Do not infer that humility is the only possible starting point or treat the passage as a prediction.
-/
namespace Talmud.WildernessToHeights
open Catalog

def test (v w : Person) (h g i x : Prop) := v=«rava» ∧ w=«rav-yosef-b-chiyya» ∧ ((h → g) ∧ (g → i) ∧ (i → x))

theorem criterion (h g i x : Prop) (q : test «rava» «rav-yosef-b-chiyya» h g i x) (k : h) :
    g ∧ i ∧ x := by
  simp [test,«rava»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (h g i x : Prop) (q : test «rava» «rav-yosef-b-chiyya» h g i x) (k : ¬x) :
    ¬h ∧ ¬g ∧ ¬i := by
  simp [test,«rava»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.WildernessToHeights
