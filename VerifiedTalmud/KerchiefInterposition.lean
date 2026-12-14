import VerifiedTalmud.Catalog

namespace Talmud.KerchiefInterposition
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:7:20.
MODELING: Restrict to the proposed solutions for ordinary waving. Assume cloth interposes, and the elder proposal answers the concern. Risk means the objection to a younger priest remains possible at that hour, not that misconduct occurred. -/

def screen (cloth : Prop) (elder : Prop) (risk : Prop) := ¬cloth ∧ (cloth ∨ elder ∨ ¬risk)

def challenge (p : Person) (risk : Prop) := p=«rabbi-chiyya» ∧ risk

theorem survivingProposal (cloth : Prop) (elder : Prop) (risk : Prop) : challenge «rabbi-chiyya» risk → (screen cloth elder risk ↔ elder ∧ ¬cloth) := by
  unfold screen challenge at *
  grind

theorem effectOfTheTimingClaim (cloth : Prop) (elder : Prop) (risk : Prop) : challenge «rabbi-chiyya» risk → (¬(screen cloth elder risk ↔ screen cloth elder False) ↔ ¬elder ∧ ¬cloth) := by
  unfold screen challenge at *
  grind

end Talmud.KerchiefInterposition
