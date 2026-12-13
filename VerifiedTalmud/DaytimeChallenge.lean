import VerifiedTalmud.Catalog

namespace Talmud.DaytimeChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 1:1:6.
MODELING: Abun’s answer suggests limiting the challenged rule to kinds that require a male. Treat this as a candidate restriction. -/

def objection (dayOnly : Prop) (nightBirth : Prop) := dayOnly ∧ nightBirth

def remaining (p : Person) (dayOnly : Prop) (nightBirth : Prop) (independent : Prop) := p=«rabbi-abun-jerusalem» ∧ dayOnly ∧ nightBirth ∧ ¬independent

theorem exactRescue (dayOnly : Prop) (nightBirth : Prop) (independent : Prop) : objection dayOnly nightBirth ∧ ¬remaining «rabbi-abun-jerusalem» dayOnly nightBirth independent ↔ objection dayOnly nightBirth ∧ independent := by
  unfold objection remaining at *
  grind

theorem chickenWitness  : objection True True ∧ ¬remaining «rabbi-abun-jerusalem» True True True := by
  unfold objection remaining at *
  grind

end Talmud.DaytimeChallenge
