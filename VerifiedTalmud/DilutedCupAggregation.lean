import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 73b:7-9. Rabbi Yohanan’s ultimate reply sets aside permitted wine and compares pooled water to prohibited wine.
MODEL: Use a supplied amount k sufficient to remove prohibited taste. No dilution ratio or individual transmitter is fixed.
-/
namespace Talmud.DilutedCupAggregation
open Catalog

def test (v : Person) (a b k : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (k≤a+b)

theorem criterion (a b k : Nat) :
    test «rabbi-yochanan-b-napacha» a b k ∧ ¬test «rabbi-yochanan-b-napacha» a 0 k ↔ a<k ∧ k-a≤b := by
  simp [test] at * <;> grind

theorem boundary (a b k x : Nat) (h : x≤b) :
    test «rabbi-yochanan-b-napacha» (a+x) (b-x) k ↔ test «rabbi-yochanan-b-napacha» a b k := by
  simp [test] at * <;> grind

end Talmud.DilutedCupAggregation
