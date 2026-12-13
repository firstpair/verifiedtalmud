import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 32b:11-13. Rabbi Yoḥanan and Reish Lakish reconstruct the Rabbis differently. Both describe Rabbi Shimon as including altar but not maintenance offerings.
MODEL: Use the two supplied classes and exclude original blemishes throughout.
-/
namespace Talmud.ValuationMatrix
open Catalog

def test (v : Person) (altar initial : Prop) := ¬initial ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ ¬altar ∨ v=«shimon-bar-yochai» ∧ altar)

theorem union (a i : Prop) :
    test «rabbi-yochanan-b-napacha» a i ↔ test «rabbi-shimon-b-lakish» a i ∨ test «shimon-bar-yochai» a i := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«shimon-bar-yochai»] at * <;> grind

theorem exclusive (a i : Prop) :
    (¬(test «rabbi-shimon-b-lakish» a i ↔ test «shimon-bar-yochai» a i)) ↔ ¬i := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ValuationMatrix
