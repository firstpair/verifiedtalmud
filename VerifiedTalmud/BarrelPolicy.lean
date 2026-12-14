import VerifiedTalmud.Catalog

namespace Talmud.BarrelPolicy
open Catalog

/- SOURCE: Bekhorot 33b:8–9.
MODELING: Compare Eliezer’s prescription to secure the barrel with Gamliel’s instruction against change. Model the final place and cover and leave the attribution of the analogy open. -/

def secure (a : Person) (s c : Prop) := a=Person.eliezer ∧ s ∧ c

def preserve (a : Person) (s c t d : Prop) := a=«rabban-gamliel» ∧ (s ↔ t) ∧ (c ↔ d)

theorem sharedOption (sheltered : Prop) (covered : Prop) : (∃ s c : Prop, secure Person.eliezer s c ∧ preserve «rabban-gamliel» sheltered covered s c) ↔ sheltered ∧ covered := by
  constructor
  · rintro ⟨s,c,h,g⟩; unfold secure preserve at *; grind
  · intro h; exact ⟨sheltered,covered,⟨rfl,h⟩,rfl,Iff.rfl,Iff.rfl⟩

theorem twoChanges (sheltered : Prop) (covered : Prop) : ¬sheltered → ¬covered → ∀ s c : Prop, secure Person.eliezer s c → ¬(s ↔ sheltered) ∧ ¬(c ↔ covered) := by
  unfold secure at *
  grind

end Talmud.BarrelPolicy
