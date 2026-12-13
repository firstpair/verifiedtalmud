import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:4:5. Rabbi Yehoshua ben Levi describes the High Priest’s meal between the two daily services.
MODEL: Model strictly ordered stages. Test room for an additional offering before the meal.
-/
namespace Talmud.HighPriestMealInterval
open Catalog

def test (v : Person) (a m e : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (a<m ∧ m<e)

theorem criterion (a m e : Nat) (_h : test «rabbi-yehoshua-b-levi» a m e) :
    (∃ x, a<x ∧ x<m) ↔ a+1<m := by
  constructor
  · rintro ⟨x,h,k⟩
    omega
  · intro h
    exact ⟨a+1,by omega,h⟩

theorem boundary (a m e : Nat) (h : test «rabbi-yehoshua-b-levi» a m e) :
    e=a+2 ↔ m=a+1 ∧ e=m+1 := by
  simp [test] at * <;> grind

end Talmud.HighPriestMealInterval
