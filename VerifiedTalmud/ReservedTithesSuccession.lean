import VerifiedTalmud.Catalog

namespace Talmud.ReservedTithesSuccession
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:2:10.
MODELING: Compare extending a tithe reservation to all named heirs with limiting it to Torah heirs, the unresolved question. Sons here means expressly reserved for sons, testing a claimant who is a son in that case. -/

def broad (sons : Prop) (heirs : Prop) := sons ∨ heirs

def narrow (sons : Prop) (heirs : Prop) (biblical : Prop) := sons ∨ (heirs ∧ biblical)

theorem openCase (sons : Prop) (heirs : Prop) (biblical : Prop) : ¬(broad sons heirs ↔ narrow sons heirs biblical) ↔ heirs ∧ ¬biblical ∧ ¬sons := by
  unfold broad narrow at *
  grind

theorem personalReservation (sons : Prop) (heirs : Prop) (biblical : Prop) : broad sons heirs ∧ narrow sons heirs biblical → ¬sons → heirs ∧ biblical := by
  unfold broad narrow at *
  grind

end Talmud.ReservedTithesSuccession
