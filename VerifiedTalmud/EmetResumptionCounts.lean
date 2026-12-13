import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 14b:2-3. Rabbi Yohanan calls for repeating emet at resumption whereas Rabbah objects to double recitation.
MODEL: Assume each instance starts with one utterance. Compare totals for a series of independent instances, isolating this disputed word.
-/
namespace Talmud.EmetResumptionCounts
open Catalog

def test (v : Person) (n x : Nat) := v=«rabbi-yochanan-b-napacha» ∧ x=n+n ∨ v=«rabbah-b-nachmani» ∧ x=n

theorem criterion (n x y : Nat) (q : test «rabbi-yochanan-b-napacha» n x) (k : test «rabbah-b-nachmani» n y) :
    x-y=n ∧ (x=y ↔ n=0) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (n m x : Nat) (q : test «rabbi-yochanan-b-napacha» n x) (k : test «rabbah-b-nachmani» m x) :
    m=n+n ∧ (n<m ↔ 0<n) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.EmetResumptionCounts
