import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 26b:8-9. Rabbi Yehoshua ben Levi gives two olives for a handful and one per burning.
MODEL: Use integer subunits per olive. Test two portions against the size constraints only, without making a sufficiency claim for sacrificial validity.
-/
namespace Talmud.DoubleBurningSize
open Catalog

def test (v : Person) (scale a b : Nat) := v=«rabbi-yehoshua-b-levi» ∧ scale≤a ∧ scale≤b

theorem feasible (s n : Nat) :
    (∃ a, a≤n ∧ test «rabbi-yehoshua-b-levi» s a (n-a)) ↔ 2*s≤n := by
  constructor
  · rintro ⟨a,h,k⟩; unfold test at k; omega
  · intro h; exact ⟨s,by omega,by simp [test]; omega⟩

theorem forced (s a b : Nat) (h : test «rabbi-yehoshua-b-levi» s a b) (k : a+b=2*s) :
    a=s ∧ b=s := by
  simp [test] at * <;> omega

end Talmud.DoubleBurningSize
