import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:8:4-5. Resh Lakish accepts judgment following reception of testimony while standing. The discussion permits later witnesses to affirm the first.
MODEL: Compare the posture ruling against a seated-only alternative, holding a first full account and matching confirmations necessary in this example.
-/
namespace Talmud.StandingTestimonyValidity
open Catalog

def test (v : Person) (strict seated full confirms : Prop) := v=«rabbi-shimon-b-lakish» ∧ (seated ∨ ¬strict) ∧ full ∧ confirms

theorem criterion (s f c : Prop) :
    test «rabbi-shimon-b-lakish» False s f c ∧ ¬test «rabbi-shimon-b-lakish» True s f c ↔ ¬s ∧ f ∧ c := by
  simp [test] at * <;> grind

theorem boundary (f c : Prop) :
    (∀ s : Prop, test «rabbi-shimon-b-lakish» False s f c) ↔ f ∧ c := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h s
    simp [test,h]

end Talmud.StandingTestimonyValidity
