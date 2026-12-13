import VerifiedTalmud.Catalog

namespace Talmud.ThreeUntannedStages
open Catalog

/- SOURCE: Shabbat 79a:8–9.
MODELING: Compare the three hide descriptions transmitted in Ulla's name. Treat each as a complete processing profile. Do not compare the physically different minimum measures. -/

def raw (p : Person) (salt : Prop) (flour : Prop) (gall : Prop) := p=«ulla» ∧ ¬salt ∧ ¬flour ∧ ¬gall

def salted (salt : Prop) (flour : Prop) (gall : Prop) := salt ∧ ¬flour ∧ ¬gall

def third (salt : Prop) (flour : Prop) (gall : Prop) := salt ∧ flour ∧ ¬gall

theorem coverageOfProfiles (salt : Prop) (flour : Prop) (gall : Prop) : raw «ulla» salt flour gall ∨ salted salt flour gall ∨ third salt flour gall ↔ ¬gall ∧ (flour → salt) := by
  unfold raw salted third at *
  grind

theorem intermediateStage (salt : Prop) (flour : Prop) (gall : Prop) : raw «ulla» salt flour gall ∨ salted salt flour gall ∨ third salt flour gall → (¬(salt ↔ flour) ↔ salted salt flour gall) := by
  unfold raw salted third at *
  grind

end Talmud.ThreeUntannedStages
