import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 124b:16. Rabbah gives the firstborn the extra portion on collected land while Rav Nahman gives it on money.
MODEL: Consider an additive extension to separate collections. l and m are the ordinary portions attributable to land and cash and x is the extra portion.
-/
namespace Talmud.CollectionMediumDispute
open Catalog

def test (v : Person) (l m x : Nat) := (v=«rabbah-b-nachmani» ∧ x=l) ∨ (v=«rav-nachman-b-yaakov» ∧ x=m)

theorem criterion (l m x y : Nat) (q : test «rabbah-b-nachmani» l m x) (h : test «rav-nachman-b-yaakov» l m y) :
    x+y=l+m ∧ (x=y ↔ 2*x=l+m) := by
  simp [test,«rabbah-b-nachmani»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (l m x y : Nat) (q : test «rabbah-b-nachmani» l m x) (h : test «rav-nachman-b-yaakov» l m y) :
    (x<y ↔ l<m) ∧ test «rabbah-b-nachmani» m l y ∧ test «rav-nachman-b-yaakov» m l x := by
  simp [test,«rabbah-b-nachmani»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.CollectionMediumDispute
