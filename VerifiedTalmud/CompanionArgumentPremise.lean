import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 49b:5. Rabbi Elazar argues from disregard for one’s own life to a warning about companionship.
MODEL: Analyze the rhetorical inference only, without endorsing its premise about a class of people. Let s and c denote care for self and companion. The bridge is that care for the companion entails care for self.
-/
namespace Talmud.CompanionArgumentPremise
open Catalog

def test (v : Person) (s c : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((c → s))

theorem criterion (s c : Prop) :
    (test «rabbi-elazar-b-pedat» s c ∧ test «rabbi-elazar-b-pedat» (¬s) (¬c)) ↔ (s ↔ c) := by
  simp [test] at * <;> grind

theorem boundary (s c : Prop) :
    ¬test «rabbi-elazar-b-pedat» s c ↔ (¬s ∧ c) := by
  simp [test] at * <;> grind

end Talmud.CompanionArgumentPremise
