import VerifiedTalmud.Catalog

namespace Talmud.BridalRoom
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 11:6:4.
MODELING: Test the broad house reading against Zeira’s reservation about actual annulment. Assume chamber entry entails house entry. -/

def reservation (p : Person) (chamber : Prop) (dissolve : Prop) := p=«rav-zera» ∧ (dissolve → chamber)

def broad (house : Prop) (dissolve : Prop) := house → dissolve

theorem prematureExtension (house : Prop) (chamber : Prop) (dissolve : Prop) : reservation «rav-zera» chamber dissolve → house → ¬chamber → ¬broad house dissolve := by
  unfold reservation broad at *
  grind

theorem consequencesOfConflation (house : Prop) (chamber : Prop) (dissolve : Prop) : reservation «rav-zera» chamber dissolve → broad house dissolve → (chamber → house) → (house ↔ chamber) := by
  unfold reservation broad at *
  grind

end Talmud.BridalRoom
