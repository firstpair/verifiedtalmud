import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:5:5. Hezekiah’s return of sanctity is qualified by redemption by the owner. Rabbi Yohanan treats redemption as effective.
MODEL: Use the proposed qualification before cutting and test freedom from renewed dedication.
-/
namespace Talmud.RedemptionAndRelapse
open Catalog

def test (v : Person) (r o : Prop) := r ∧ (v=«hizkiyah-b-hiyya» ∧ ¬o ∨ v=«rabbi-yochanan-b-napacha»)

theorem criterion (r o : Prop) :
    test «rabbi-yochanan-b-napacha» r o ∧ ¬test «hizkiyah-b-hiyya» r o ↔ r ∧ o := by
  simp [test,«hizkiyah-b-hiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (r o : Prop) :
    test «hizkiyah-b-hiyya» r o ∧ test «rabbi-yochanan-b-napacha» r o ↔ r ∧ ¬o := by
  simp [test,«hizkiyah-b-hiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RedemptionAndRelapse
