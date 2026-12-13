import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 4:1:7. Rabbi Yonah describes one and two shares in a melon worth more sold together.
MODEL: Suppose the intact sale is divided in exact thirds and compare with the separate values for the two holders.
-/
namespace Talmud.MelonJointValue
open Catalog

def test (v : Person) (a b x : Nat) := v=«rabbi-yonah» ∧ (a+b<3*x)

theorem criterion (a b x : Nat) (h : test «rabbi-yonah» a b x) :
    a<x ∨ b<2*x := by
  simp [test] at * <;> grind

theorem boundary (a b x : Nat) (h : test «rabbi-yonah» a b x) (k : x≤a) :
    a-x<2*x-b := by
  simp [test] at * <;> grind

end Talmud.MelonJointValue
