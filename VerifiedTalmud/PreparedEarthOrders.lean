import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 7b:19-21. Rabbah and Rav Yosef report different orders for the School of Shammai’s response to an inquiry.
MODEL: Represent the three stages by distinct times. Compare the orders without attributing Abaye’s proposed explanation to either speaker.
-/
namespace Talmud.PreparedEarthOrders
open Catalog

def test (v : Person) (d s c : Nat) := (v=«rabbah-b-nachmani» ∧ s<d ∧ d<c ∨ v=«rav-yosef-b-chiyya» ∧ d<s ∧ s<c)

theorem criterion (d s c : Nat) :
    test «rabbah-b-nachmani» d s c ∨ test «rav-yosef-b-chiyya» d s c ↔ d<c ∧ s<c ∧ s≠d := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (d s c : Nat) (h : test «rabbah-b-nachmani» d s c ∨ test «rav-yosef-b-chiyya» d s c) :
    (test «rabbah-b-nachmani» s d c ↔ test «rav-yosef-b-chiyya» d s c) ∧ (test «rabbah-b-nachmani» d s c ↔ ¬test «rav-yosef-b-chiyya» d s c) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.PreparedEarthOrders
