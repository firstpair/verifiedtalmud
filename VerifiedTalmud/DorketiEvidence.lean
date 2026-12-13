import VerifiedTalmud.Catalog

namespace Talmud.DorketiEvidence
open Catalog

/- SOURCE: Ketubot 10b:4.
MODELING: Gamliel the Elder’s narrative as an evidential counterexample. Family confirmation can explain the observation independently of the accusation. No medical generalization. -/

def compatible (p : Person) (family : Prop) (absence : Prop) (adverse : Prop) := p=«rabban-gamliel-hazaken-(i)» ∧ (absence ↔ family ∨ adverse)

theorem alternativeExplanation (family : Prop) (absence : Prop) : family → absence → compatible «rabban-gamliel-hazaken-(i)» family absence False := by
  unfold compatible at *
  grind

theorem hiddenPremise (family : Prop) (absence : Prop) : absence → (¬compatible «rabban-gamliel-hazaken-(i)» family absence False ↔ ¬family) := by
  unfold compatible at *
  grind

end Talmud.DorketiEvidence
