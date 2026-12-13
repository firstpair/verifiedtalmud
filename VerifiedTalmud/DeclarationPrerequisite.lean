import VerifiedTalmud.Catalog

namespace Talmud.DeclarationPrerequisite
open Catalog

/- SOURCE: Kiddushin 21b:14–16.
MODELING: Analyze Nahman’s textual challenge. Independent means the stated rationale is necessary because the required declaration could otherwise be made. This is an explicit interpretive premise. -/

def bridge (p : Person) (permitted : Prop) (declaration : Prop) (independent : Prop) := p=«rav-nachman-b-yaakov» ∧ (independent → declaration) ∧ (declaration → permitted)

def denial (p : Person) (permitted : Prop) := p=«shmuel-(amora)» ∧ ¬permitted

theorem redundancy (permitted : Prop) (declaration : Prop) (independent : Prop) : bridge «rav-nachman-b-yaakov» permitted declaration independent → denial «shmuel-(amora)» permitted → ¬declaration ∧ ¬independent := by
  unfold bridge denial at *
  grind

theorem weakReading (permitted : Prop) (declaration : Prop) (independent : Prop) : ¬independent → ¬declaration → denial «shmuel-(amora)» permitted → bridge «rav-nachman-b-yaakov» permitted declaration independent := by
  unfold bridge denial at *
  grind

end Talmud.DeclarationPrerequisite
