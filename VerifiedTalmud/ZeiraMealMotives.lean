import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 2:5:6. The narrative leaves Rabbi Zeira’s refusal to eat at a celebration unexplained between two motives.
MODEL: Consider only the suggested explanations, abstention before Musaf and reluctance to leave home during the Festival. Let p and f indicate circumstances activating each, and compare them without deciding.
-/
namespace Talmud.ZeiraMealMotives
open Catalog

def test (v : Person) (u p f : Prop) := v=«rav-zera» ∧ ((u ∧ p) ∨ (¬u ∧ f))

theorem criterion (p f : Prop) :
    test «rav-zera» True p f ∧ test «rav-zera» False p f ↔ p ∧ f := by
  simp [test] at * <;> grind

theorem boundary (u p f : Prop) (q : test «rav-zera» u p f) :
    (¬test «rav-zera» (¬u) p f ↔ ¬(p ↔ f)) := by
  simp [test] at * <;> grind

end Talmud.ZeiraMealMotives
