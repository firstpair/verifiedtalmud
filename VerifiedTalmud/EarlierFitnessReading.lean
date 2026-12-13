import VerifiedTalmud.Catalog

namespace Talmud.EarlierFitnessReading
open Catalog

/- SOURCE: Zevachim 93a:12–13.
MODELING: Compare Akiva and Shimon for offerings now disqualified, holding garment contact fixed. -/

def akiva (p : Person) (hadFitness : Prop) (requiresWash : Prop) := p=Person.akiva ∧ (requiresWash ↔ hadFitness)

def shimon (p : Person) (requiresWash : Prop) := p=«shimon-bar-yochai» ∧ ¬requiresWash

theorem sharedRuling (hadFitness : Prop) (requiresWash : Prop) : akiva Person.akiva hadFitness requiresWash ∧ shimon «shimon-bar-yochai» requiresWash ↔ ¬hadFitness ∧ ¬requiresWash := by
  unfold akiva shimon at *
  grind

theorem evidenceFromARequirement (hadFitness : Prop) (requiresWash : Prop) : (akiva Person.akiva hadFitness requiresWash ∨ shimon «shimon-bar-yochai» requiresWash) → requiresWash → hadFitness ∧ akiva Person.akiva hadFitness requiresWash ∧ ¬shimon «shimon-bar-yochai» requiresWash := by
  unfold akiva shimon at *
  grind

end Talmud.EarlierFitnessReading
