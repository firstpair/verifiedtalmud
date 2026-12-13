import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 9:5:5. Rabbi Yohanan faces an objection from excluded family clothing and the fixed fifty sela valuation.
MODEL: Hold the obligation at the stated example and compare numerical coverage with or without clothing. No ruling on what can be pledged.
-/
namespace Talmud.GarmentValueReserve
open Catalog

def test (v : Person) (a c : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (50≤a+c)

theorem criterion (a c : Nat) :
    test «rabbi-yochanan-b-napacha» a c ∧ ¬test «rabbi-yochanan-b-napacha» a 0 ↔ a<50 ∧ 50-a≤c := by
  simp [test] at * <;> grind

theorem boundary (a c : Nat) (h : a<50) :
    test «rabbi-yochanan-b-napacha» a c ∧ ¬test «rabbi-yochanan-b-napacha» a (c-1) ↔ a+c=50 := by
  simp [test] at * <;> grind

end Talmud.GarmentValueReserve
