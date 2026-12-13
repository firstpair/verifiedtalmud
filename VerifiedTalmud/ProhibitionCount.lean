import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 47b:7-8. Rabbi Ḥiyya reports two counts for eating and three for cooking. Rabba’s proposed substitution shifts a count to eating.
MODEL: Test the objection by counting categories in repeated independent examples, not sanctions.
-/
namespace Talmud.ProhibitionCount
open Catalog

def test (v : Person) (cases eating cooking : Nat) := if v=«rabbi-chiyya» then eating=2*cases ∧ cooking=3*cases else eating=3*cases ∧ cooking=2*cases

theorem total (n a b c d : Nat) (h : test «rabbi-chiyya» n a b) (k : test «rabbah-b-nachmani» n c d) :
    a+b=c+d ∧ c-a=n := by
  simp [test,«rabbi-chiyya»,«rabbah-b-nachmani»] at * <;> omega

theorem incompatible (n a b : Nat) :
    (test «rabbi-chiyya» n a b ∧ test «rabbah-b-nachmani» n a b) ↔ n=0 ∧ a=0 ∧ b=0 := by
  simp [test,«rabbi-chiyya»,«rabbah-b-nachmani»] at * <;> omega

end Talmud.ProhibitionCount
