import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 102a:11. Rabbi Yehoshua ben Korha distinguishes oral debts as rescuing money otherwise at risk.
MODEL: In the stated collection restriction take d and e as outstanding amounts in two separate debts and a and b as their documentary protection. Count only the two otherwise eligible claims.
-/
namespace Talmud.RescueOralDebts
open Catalog

open Classical
def test (v : Person) (a b : Prop) (d e x : Nat) := v=«rabbi-yehoshua-b-korha» ∧ (x=(if a then 0 else d)+(if b then 0 else e))

theorem criterion (a b : Prop) (d e x : Nat) (q : test «rabbi-yehoshua-b-korha» a b d e x) :
    x=d+e ↔ (a → d=0) ∧ (b → e=0) := by
  classical
  by_cases s : a <;> by_cases t : b <;> simp [test,s,t] at * <;> omega

theorem boundary (a b : Prop) (d e x y : Nat) (q : test «rabbi-yehoshua-b-korha» a b d e x) (h : test «rabbi-yehoshua-b-korha» (¬a) (¬b) d e y) :
    x+y=d+e := by
  classical
  by_cases s : a <;> by_cases t : b <;> simp [test,s,t] at * <;> omega

end Talmud.RescueOralDebts
