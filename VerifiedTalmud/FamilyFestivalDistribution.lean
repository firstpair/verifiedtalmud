import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 10:1:6. Yehuda calls for appropriate gifts for women and for children.
MODEL: Assume distinct supplies with one suitable item per recipient. Test why a single combined count alone may fail.
-/
namespace Talmud.FamilyFestivalDistribution
open Catalog

def test (v : Person) (women children adultGifts childGifts : Nat) := v=«rabbi-yehudah-b-ilai» ∧ women≤adultGifts ∧ children≤childGifts

theorem criterion (w c a b : Nat) (_h : w+c=a+b) :
    test «rabbi-yehudah-b-ilai» w c a b ↔ w=a ∧ c=b := by
  simp [test] at * <;> grind

theorem boundary (w c a b : Nat) (_h : w+c≤a+b) (_k : ¬test «rabbi-yehudah-b-ilai» w c a b) :
    (a<w ∧ c<b) ∨ (b<c ∧ w<a) := by
  simp [test] at * <;> grind

end Talmud.FamilyFestivalDistribution
