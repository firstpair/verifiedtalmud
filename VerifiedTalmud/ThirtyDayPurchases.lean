import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:3:2. Rabbi Yehoshua ben Levi’s thirty days are illustrated by classing the first and middle purchases together but separating the first and last.
MODEL: Choose a half-open elapsed interval of thirty days, interpreting the endpoint in the example as thirty elapsed days. This is a boundary convention for the comparison.
-/
namespace Talmud.ThirtyDayPurchases
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (a≤b ∧ b-a<30)

theorem criterion (a b c : Nat) (h : test «rabbi-yehoshua-b-levi» a b) (q : test «rabbi-yehoshua-b-levi» b c) :
    ¬test «rabbi-yehoshua-b-levi» a c ↔ 30≤(b-a)+(c-b) := by
  simp [test] at * <;> grind

theorem boundary (a k : Nat) :
    (test «rabbi-yehoshua-b-levi» a (a+k) ∧ test «rabbi-yehoshua-b-levi» (a+k) (a+30) ∧ ¬test «rabbi-yehoshua-b-levi» a (a+30)) ↔ 0<k ∧ k<30 := by
  simp [test] at * <;> grind

end Talmud.ThirtyDayPurchases
