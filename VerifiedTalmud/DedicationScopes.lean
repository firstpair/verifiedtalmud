import VerifiedTalmud.Catalog

namespace Talmud.DedicationScopes
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 4:4:4.
MODELING: Flags indicate disputes rather than outcomes. Compare the two reports from Rav with Yohanan’s both-disputed account. -/

def zeira (p : Person) (flock : Prop) (estate : Prop) := p=«rav-zera» ∧ ¬flock ∧ estate

def abba (p : Person) (flock : Prop) (estate : Prop) := p=«rabbi-abba» ∧ flock ∧ ¬estate

def both (p : Person) (flock : Prop) (estate : Prop) := p=«rabbi-yochanan-b-napacha» ∧ flock ∧ estate

theorem reportAlternatives (flock : Prop) (estate : Prop) : zeira «rav-zera» flock estate ∨ abba «rabbi-abba» flock estate ↔ (flock ↔ ¬estate) := by
  unfold zeira abba at *
  grind

theorem exhaustion (flock : Prop) (estate : Prop) : zeira «rav-zera» flock estate ∨ abba «rabbi-abba» flock estate ∨ both «rabbi-yochanan-b-napacha» flock estate ↔ estate ∨ flock := by
  unfold zeira abba both at *
  grind

end Talmud.DedicationScopes
