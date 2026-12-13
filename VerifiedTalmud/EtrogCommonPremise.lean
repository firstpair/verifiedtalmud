import VerifiedTalmud.Catalog

namespace Talmud.EtrogCommonPremise
open Catalog

/- SOURCE: Sukkah 35a:7–9.
MODELING: Preserve the unassigned speakers. Compare the discarded value-only test with the revised dispute in which both parties require permission to eat. -/

def old (value : Prop) := value

def weak (edible : Prop) := edible

def strict (edible : Prop) (value : Prop) := edible ∧ value

theorem impureHeave (edible : Prop) (value : Prop) : (old value ∧ ¬strict edible value ↔ value ∧ ¬edible) ∧ (weak edible ∧ ¬strict edible value ↔ edible ∧ ¬value) := by
  unfold old weak strict at *
  grind

theorem noCounterexampleOverlap (edible : Prop) (value : Prop) : old value → ¬weak edible → ¬strict edible value ∧ (weak edible ↔ strict edible value) := by
  unfold old weak strict at *
  grind

end Talmud.EtrogCommonPremise
