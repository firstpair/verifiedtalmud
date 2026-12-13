import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:5:20. Reish Lakish illustrates double separation by two travelers each going one mile after meeting.
MODEL: Extend the straight line example to unequal outward distances without treating the parable as a quantitative spiritual rule.
-/
namespace Talmud.OpposingWalks
open Catalog

def test (v : Person) (a b g : Nat) := v=«rabbi-shimon-b-lakish» ∧ (a+b=g)

theorem criterion (a b g : Nat) (h : test «rabbi-shimon-b-lakish» a b g) :
    g=2*a ↔ a=b := by
  simp [test] at * <;> grind

theorem boundary (a b g : Nat) (h : test «rabbi-shimon-b-lakish» a b g) :
    g=2 ∧ a>0 ∧ b>0 ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> grind

end Talmud.OpposingWalks
