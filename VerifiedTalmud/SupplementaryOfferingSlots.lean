import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 70a:21-23. Rava appeals to the school tradition for Rabbi Eliezer and the Tosefta for Rabbi Akiva.
MODEL: Count only the bull and seven lambs, not the exterior goat or daily offerings. Compare their morning and afternoon totals on these two accounts.
-/
namespace Talmud.SupplementaryOfferingSlots
open Catalog

def test (v : Person) (m a : Nat) := m+a=8 ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ a=8 ∨ v=«rabbi-akiva» ∧ m=8)

theorem criterion (m a : Nat) (h : test «rabbi-eliezer-b-hyrcanus» m a) :
    test «rabbi-akiva» a m ∧ m<a := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (m a : Nat) (h : m+a=8) :
    ¬test «rabbi-eliezer-b-hyrcanus» m a ∧ ¬test «rabbi-akiva» m a ↔ 0<m ∧ 0<a := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.SupplementaryOfferingSlots
