import VerifiedTalmud.Catalog

namespace Talmud.SecondWitnessSet
open Catalog

/- SOURCE: Sanhedrin 24a:3–5.
MODELING: Compare independent proof with extension from a parallel successful claim. Leave the unnamed allocation of opinions in paragraph five open. -/

def independent (backup : Prop) (proved : Prop) := backup ∧ proved

def expanded (backup : Prop) (proved : Prop) (parallel : Prop) := backup ∧ (proved ∨ parallel)

theorem effectOfInference (backup : Prop) (proved : Prop) (parallel : Prop) : expanded backup proved parallel ∧ ¬independent backup proved ↔ backup ∧ parallel ∧ ¬proved := by
  unfold independent expanded at *
  grind

theorem sharedLimitation (backup : Prop) (proved : Prop) (parallel : Prop) : ¬backup → ¬independent backup proved ∧ ¬expanded backup proved parallel := by
  unfold independent expanded at *
  grind

end Talmud.SecondWitnessSet
