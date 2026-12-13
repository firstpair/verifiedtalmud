import VerifiedTalmud.Catalog

namespace Talmud.HeirQualification
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 1:5:6.
MODELING: Yohanan’s heir case. Model the challenge assigning ordinary agency during health and ownership after death. Illness leaves room for the distinct case rather than proving entitlement. -/

def challenge (p : Person) (alive : Prop) (ill : Prop) (agent : Prop) (owner : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((alive ∧ ¬ill) → agent) ∧ (¬alive → owner)

theorem remainingPossibility (alive : Prop) (ill : Prop) (agent : Prop) (owner : Prop) : challenge «rabbi-yochanan-b-napacha» alive ill agent owner → ¬agent → ¬owner → alive ∧ ill := by
  unfold challenge at *
  grind

theorem consistencyTest (alive : Prop) (ill : Prop) : challenge «rabbi-yochanan-b-napacha» alive ill False False ↔ alive ∧ ill := by
  unfold challenge at *
  grind

end Talmud.HeirQualification
