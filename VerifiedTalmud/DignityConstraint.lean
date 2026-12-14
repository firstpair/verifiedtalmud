import VerifiedTalmud.Catalog

namespace Talmud.DignityConstraint
open Catalog

/- SOURCE: Sanhedrin 45a:7–8.
MODELING: Distinguish the premise that warning is already effective from the separate norm of avoiding needless humiliation in Nahman’s report. Extra denotes added humiliation. -/

def goal (sufficient : Prop) (extra : Prop) (warned : Prop) := warned ↔ sufficient ∨ extra

def dignity (p : Person) (sufficient : Prop) (extra : Prop) := p=«rav-nachman-b-yaakov» ∧ (sufficient → ¬extra)

theorem twoRequirements (sufficient : Prop) (extra : Prop) (warned : Prop) : sufficient → goal sufficient extra warned → extra → warned ∧ ¬dignity «rav-nachman-b-yaakov» sufficient extra := by
  unfold goal dignity at *
  grind

theorem compatibility (sufficient : Prop) (extra : Prop) : sufficient → ((goal sufficient extra True ∧ dignity «rav-nachman-b-yaakov» sufficient extra) ↔ ¬extra) := by
  unfold goal dignity at *
  grind

end Talmud.DignityConstraint
