import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 31a:11-12. Rabbi Yohanan cites a produce dispute in which Rabbi Yehuda and his colleagues disagree over who enjoyed the fruit.
MODEL: Test whether a permitted precedent distinguishes Rabbi Yehuda’s broader allowance from the restrictive account, using the buyer and seller as exclusive alternatives.
-/
namespace Talmud.DisputedFruitPrecedent
open Catalog

def test (v : Person) (b p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ p ∨ v=«rabbi-yochanan-b-napacha» ∧ (p ↔ ¬b)

theorem criterion (b p : Prop) :
    test «rabbi-yehudah-b-ilai» b p ∧ test «rabbi-yochanan-b-napacha» b p ↔ ¬b ∧ p := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b p : Prop) (q : test «rabbi-yehudah-b-ilai» b p) :
    ¬test «rabbi-yochanan-b-napacha» b p ∧ test «rabbi-yochanan-b-napacha» (¬b) p ↔ b := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DisputedFruitPrecedent
