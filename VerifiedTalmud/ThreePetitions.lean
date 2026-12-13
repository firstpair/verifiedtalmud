import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 4a:4-7. Rabbi Yonatan reports two favorable answers among three problematic requests. Saul’s was favorable and Jephthah’s was not.
MODEL: Use binary favorable-answer counts and test the aggregate against each identified answer.
-/
namespace Talmud.ThreePetitions
open Catalog

def test (v : Person) (saul jephthah : Person) (first second third : Nat) := v=«rabbi-yonatan» ∧ saul=«king-saul» ∧ jephthah=«yiftach» ∧ first≤1 ∧ second≤1 ∧ third≤1 ∧ first+second+third=2

theorem criterion (a b : Nat) :
    test «rabbi-yonatan» «king-saul» «yiftach» a b 0 ↔ a=1 ∧ b=1 := by
  simp [test,«rabbi-yonatan»,«king-saul»,«yiftach»] at * <;> grind

theorem boundary (a c : Nat) :
    test «rabbi-yonatan» «king-saul» «yiftach» a 1 c ↔ a+c=1 := by
  simp [test,«rabbi-yonatan»,«king-saul»,«yiftach»] at * <;> grind

end Talmud.ThreePetitions
