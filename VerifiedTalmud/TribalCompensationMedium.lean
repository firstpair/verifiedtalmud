import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 122a:10-11. Rabbi Eliezer and Rabbi Yehoshua assign compensation for distance differences to money and land respectively.
MODEL: Measure the shortfall and both payments in common value units. Assume exact compensation exclusively in the stated medium without fixing a price of land.
-/
namespace Talmud.TribalCompensationMedium
open Catalog

def test (v : Person) (d m l : Nat) := m+l=d ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ l=0 ∨ v=«rabbi-yehoshua-b-hananyah» ∧ m=0)

theorem criterion (d m l : Nat) (q : test «rabbi-eliezer-b-hyrcanus» d m l) :
    test «rabbi-yehoshua-b-hananyah» d m l ↔ d=0 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (d m l : Nat) (q : test «rabbi-eliezer-b-hyrcanus» d m l) :
    test «rabbi-yehoshua-b-hananyah» d l m ∧ (d>0 → l<m) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.TribalCompensationMedium
