import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 38b:4. Rav Hisda contrasts Rav and Rabbi Yohanan with a rule reversing the raw blessing.
MODEL: Use a positive flag for the ground blessing and negative for the general blessing. Compare these reported formulations alone.
-/
namespace Talmud.BoiledVegetableInversion
open Catalog

def test (v : Person) (r c : Prop) := v=«rav» ∧ c ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬c ∨ v=«rav-chisda» ∧ (c ↔ ¬r)

theorem criterion (r c : Prop) (q : test «rav-chisda» r c) :
    (test «rav» r c ↔ ¬r) ∧ (test «rabbi-yochanan-b-napacha» r c ↔ r) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»,«rav-chisda»] at * <;> grind

theorem boundary (r c : Prop) (q : test «rav-chisda» r c) :
    test «rav-chisda» (¬r) (¬c) ∧ ¬test «rav-chisda» (¬r) c := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»,«rav-chisda»] at * <;> grind

end Talmud.BoiledVegetableInversion
