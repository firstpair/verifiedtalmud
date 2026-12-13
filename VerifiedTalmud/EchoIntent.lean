import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 4:3:4. Simeon releases the second woman on a declaration of intent to match the first's status.
MODEL: after annulment, compare a blanket release and a blanket refusal across a group of independent replies.
-/
namespace Talmud.EchoIntent
open Catalog

def release (v : Person) (declared : Prop) := v = «shimon-bar-yochai» ∧ declared

theorem mixed {α : Type} (intent : α → Prop) :
    (∃ i j, release «shimon-bar-yochai» (intent i) ∧
       ¬ release «shimon-bar-yochai» (intent j)) ↔
    ¬ (∀ i, intent i) ∧ ¬ (∀ i, ¬ intent i) := by
  simp [release]
  grind

theorem noUniformRule {α : Type} (intent : α → Prop) :
    (∃ b : Prop, ∀ i, release «shimon-bar-yochai» (intent i) ↔ b) ↔
      (∀ i, intent i) ∨ (∀ i, ¬ intent i) := by
  constructor
  · rintro ⟨b,h⟩
    by_cases t : b <;> simp [release,t] at h <;> grind
  · rintro (a|a)
    · exact ⟨True,fun i => by simp [release,a i]⟩
    · exact ⟨False,fun i => by simp [release,a i]⟩

end Talmud.EchoIntent
