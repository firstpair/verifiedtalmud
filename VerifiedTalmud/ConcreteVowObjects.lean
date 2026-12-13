import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 13b:4-5. Rav Yehuda reads the vow as applying to a concrete organ rather than a bare activity.
MODEL: Compare the concreteness screen for vows with the absence of this screen for oaths. Other grounds held fixed.
-/
namespace Talmud.ConcreteVowObjects
open Catalog

def test (v : Person) (concrete bare framed eligible : Nat) := v=«rav-yehudah-b-yechezkel» ∧ framed≤bare ∧ eligible=concrete+framed

theorem criterion (c b f e : Nat) (h : test «rav-yehudah-b-yechezkel» c b f e) :
    c+b-e=b-f ∧ (c+b=e ↔ f=b) := by
  simp [test] at * <;> grind

theorem boundary (c b f e k : Nat) (h : test «rav-yehudah-b-yechezkel» c b f e) :
    test «rav-yehudah-b-yechezkel» c b (f+k) (e+k) ↔ k≤b-f := by
  simp [test] at * <;> grind

end Talmud.ConcreteVowObjects
