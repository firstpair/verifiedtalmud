import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:1:5. Rabbi Yohanan requires partial admission in the theft claim, a requirement his colleagues dispute.
MODEL: Measure claim and admission in whole units and isolate only this necessary condition, leaving oath and compensation separate.
-/
namespace Talmud.TheftPartialAdmission
open Catalog

def test (v : Person) (c a : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<a ∧ a<c)

theorem criterion (c a : Nat) (q : test «rabbi-yochanan-b-napacha» c a) :
    test «rabbi-yochanan-b-napacha» c (c-a) ∧ 2≤c := by
  simp [test] at * <;> grind

theorem boundary (c a : Nat) (q : test «rabbi-yochanan-b-napacha» c a) :
    ¬test «rabbi-yochanan-b-napacha» c (a+1) ↔ c=a+1 := by
  simp [test] at * <;> grind

end Talmud.TheftPartialAdmission
