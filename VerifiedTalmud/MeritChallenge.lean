import VerifiedTalmud.Catalog

namespace Talmud.MeritChallenge
open Catalog

/- SOURCE: Nedarim 31b:13.
MODELING: Joshua ben Korha cites Moses against unconditional sufficiency of prior merits. Only the evaluation of that episode is encoded. -/

def episode (p : Person) (negligent : Prop) (merit : Prop) (protectedCase : Prop) := p=«rabbi-yehoshua-b-korha» ∧ negligent ∧ merit ∧ ¬protectedCase

def shield (merit : Prop) (protectedCase : Prop) := merit → protectedCase

theorem limitOnProtection (negligent : Prop) (merit : Prop) (protectedCase : Prop) : episode «rabbi-yehoshua-b-korha» negligent merit protectedCase → ¬shield merit protectedCase ∧ ((merit ∧ ¬negligent) → protectedCase) := by
  unfold episode shield at *
  grind

theorem exceptionNeeded (merit : Prop) (negligent protectedCase qualifies : Prop) : episode «rabbi-yehoshua-b-korha» negligent merit protectedCase → (merit ∧ qualifies → protectedCase) → ¬qualifies := by
  unfold episode at *
  grind

end Talmud.MeritChallenge
