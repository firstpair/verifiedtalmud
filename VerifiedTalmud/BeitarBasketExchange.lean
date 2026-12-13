import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 58a:1-2. Rabbi Yannai son of Rabbi Yishmael and the baraita exchange basket counts and capacities.
MODEL: Model aggregate seah by each account without assigning the head and arm categories to speakers or estimating the number of items.
-/
namespace Talmud.BeitarBasketExchange
open Catalog

def test (v : Person) (r : Prop) (n : Nat) := v=«rabbi-yannai-b-yishmael» ∧ ((r ∧ n=3*40 ∨ ¬r ∧ n=40*3))

theorem criterion (x y : Nat) (h : test «rabbi-yannai-b-yishmael» True x) (q : test «rabbi-yannai-b-yishmael» False y) :
    x=y ∧ x+y=240 := by
  simp [test] at * <;> grind

theorem boundary (x y a b : Nat) (h : test «rabbi-yannai-b-yishmael» True x) (q : test «rabbi-yannai-b-yishmael» False y) (i : a≤3) (j : b≤40) :
    x-40*a=y-3*b ↔ a=0 ∧ b=0 ∨ a=3 ∧ b=40 := by
  simp [test] at * <;> omega

end Talmud.BeitarBasketExchange
