import VerifiedTalmud.Catalog

namespace Talmud.PracticalTithing
open Catalog

/- SOURCE: Jerusalem Talmud Demai 3:4:10.
MODELING: Distinguish underlying exemption from actual separation by practice, and contrast the two accounts of payment from the tribe. -/

def simeon (p : Person) (separateDuty : Prop) (paid : Prop) := p=«shimon-bar-yochai» ∧ separateDuty ∧ paid

def sages (separateDuty : Prop) (paid : Prop) := separateDuty ∧ ¬paid

def practice (p : Person) (exempt : Prop) (separateDuty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (exempt → separateDuty)

theorem practicalConvergence (exempt : Prop) (separateDuty : Prop) (paid : Prop) : practice «rabbi-yochanan-b-napacha» exempt separateDuty → exempt → (simeon «shimon-bar-yochai» separateDuty paid ∨ sages separateDuty paid) ∧ ¬(simeon «shimon-bar-yochai» separateDuty paid ∧ sages separateDuty paid) := by
  unfold simeon sages practice at *
  grind

theorem exemptionAlone (exempt : Prop) (separateDuty : Prop) (paid : Prop) : exempt → (exempt → ¬separateDuty) → ¬simeon «shimon-bar-yochai» separateDuty paid ∧ ¬sages separateDuty paid ∧ ¬practice «rabbi-yochanan-b-napacha» exempt separateDuty := by
  unfold simeon sages practice at *
  grind

end Talmud.PracticalTithing
