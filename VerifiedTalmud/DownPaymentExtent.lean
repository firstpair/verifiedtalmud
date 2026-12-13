import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 48b:6. Rav measures acquisition by the down payment and Rabbi Yohanan by the whole transaction.
MODEL: Compare acquired value for a positive installment no larger than total price. Abstract from remedies, contract clauses and distinctions by property class.
-/
namespace Talmud.DownPaymentExtent
open Catalog

def test (v : Person) (p t x : Nat) := 0<p ∧ p≤t ∧ ((v=«rav» ∧ x=p) ∨ (v=«rabbi-yochanan-b-napacha» ∧ x=t))

theorem criterion (p t x y : Nat) (h : test «rav» p t x) (q : test «rabbi-yochanan-b-napacha» p t y) :
    y-x=t-p ∧ (x=y ↔ p=t) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p t x y k : Nat) (h : test «rav» p t x) (q : test «rabbi-yochanan-b-napacha» p t y) (s : p+k≤t) :
    test «rav» (p+k) t (x+k) ∧ test «rabbi-yochanan-b-napacha» (p+k) t y ∧ y-(x+k)=t-p-k := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DownPaymentExtent
