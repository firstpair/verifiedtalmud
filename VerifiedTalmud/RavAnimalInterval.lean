import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 1:3:8. Rav calculates time remaining and an adjacent teaching bounds the interval between lunar and solar years. A challenge follows.
MODEL: Study only the proposed bounds on whole elapsed units. Keep both year lengths symbolic without endorsing the rule.
-/
namespace Talmud.RavAnimalInterval
open Catalog

def test (v : Person) (lunar solar start now : Nat) := v=«rav» ∧ start+lunar≤now ∧ now≤start+solar

theorem criterion (l s a t : Nat) (_h : test «rav» l s a t) :
    t-(a+l)+(a+s-t)=s-l := by
  simp [test] at * <;> grind

theorem boundary (l s a b t : Nat) (_h : a≤b) (_k : test «rav» l s a t) (_m : test «rav» l s b t) :
    b-a≤s-l := by
  simp [test] at * <;> grind

end Talmud.RavAnimalInterval
