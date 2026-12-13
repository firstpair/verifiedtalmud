import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 14a:9-11. Rav Nahman bar Yitzhak distinguishes selection of several birds and Rabbi Yehuda’s teaching supplies ordinary-purpose exceptions.
MODEL: Compare pointing to one white rooster with choosing several including it, without an express color demand. Restrict a social occasion to the picnic reading, separately allowing illness.
-/
namespace Talmud.WhiteRoosterSelection
open Catalog

def test (v w : Person) (m s i : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rav-nahman-b-yitzhak» ∧ (m ∨ s ∨ i)

theorem criterion (s i : Prop) :
    test «rabbi-yehudah-b-ilai» «rav-nahman-b-yitzhak» True s i ∧ ¬test «rabbi-yehudah-b-ilai» «rav-nahman-b-yitzhak» False s i ↔ ¬s ∧ ¬i := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (m s i : Prop) :
    (test «rabbi-yehudah-b-ilai» «rav-nahman-b-yitzhak» m s False ∧ test «rabbi-yehudah-b-ilai» «rav-nahman-b-yitzhak» m False i) ↔ m ∨ s ∧ i := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.WhiteRoosterSelection
