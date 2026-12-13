import VerifiedTalmud.Catalog

namespace Talmud.FindAndWorkAuthority
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 1:5:3.
MODELING: Compare Johanan's employment-based criterion with the separate spousal explanation. The special case is tested without choosing between the two later rationales. -/

def work (p : Person) (canReassign : Prop) := p=«rabbi-yochanan-b-napacha» ∧ canReassign

def extended (p : Person) (canReassign : Prop) (spouse : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (canReassign ∨ spouse)

theorem scopeOfObjection (canReassign : Prop) (spouse : Prop) : extended «rabbi-yochanan-b-napacha» canReassign spouse ∧ ¬work «rabbi-yochanan-b-napacha» canReassign ↔ spouse ∧ ¬canReassign := by
  unfold work extended at *
  grind

theorem attributionLimit (canReassign : Prop) (spouse : Prop) : extended «rabbi-yochanan-b-napacha» canReassign spouse → (¬spouse → canReassign) ∧ extended «rabbi-yochanan-b-napacha» False True ∧ ¬work «rabbi-yochanan-b-napacha» False := by
  unfold work extended at *
  grind

end Talmud.FindAndWorkAuthority
