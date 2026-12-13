import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 3:1:4. Resh Lakish’s reports on Rabbi Akiva are reconciled by positing two transmitters on whether speech is action.
MODEL: Encode the conflicting characterizations as an assignment of a classification to each transmitter. No identities inferred for the pair.
-/
namespace Talmud.SpeechPrecedentTraditions
open Catalog

def test (v w : Person) (f : Nat → Prop) (a b : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-akiva» ∧ ¬f a ∧ f b

theorem criterion (f : Nat → Prop) (a b : Nat) (h : test «rabbi-shimon-b-lakish» «rabbi-akiva» f a b) :
    a≠b ∧ ¬test «rabbi-shimon-b-lakish» «rabbi-akiva» f b a := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

theorem boundary (a b : Nat) :
    (∃ f, test «rabbi-shimon-b-lakish» «rabbi-akiva» f a b) ↔ a≠b := by
  constructor
  · rintro ⟨f,h⟩
    exact (criterion f a b h).1
  · intro h
    exact ⟨fun n => n=b, rfl, rfl, h, rfl⟩

end Talmud.SpeechPrecedentTraditions
