import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:1:9. Rabbi Elazar reconstructs a deception exploiting two conflicting obligations.
MODEL: In the reported scheme assume a binding oath and standing decree. Track their separate breaches for the two contemplated dispositions. This analyzes the alleged dilemma without endorsing its assumptions.
-/
namespace Talmud.TreatyDilemma
open Catalog

def test (v : Person) (k o d : Prop) := v=«rabbi-elazar-b-pedat» ∧ (((o ↔ ¬k) ∧ (d ↔ k)))

theorem criterion (k o d : Prop) (h : test «rabbi-elazar-b-pedat» k o d) :
    (o ∨ d) ∧ ¬(o ∧ d) := by
  simp [test] at * <;> grind

theorem boundary (k o d : Prop) (h : test «rabbi-elazar-b-pedat» k o d) :
    test «rabbi-elazar-b-pedat» (¬k) d o ∧ ¬test «rabbi-elazar-b-pedat» (¬k) o d := by
  simp [test] at * <;> grind

end Talmud.TreatyDilemma
