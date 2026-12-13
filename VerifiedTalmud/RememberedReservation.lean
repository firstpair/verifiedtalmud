import VerifiedTalmud.Catalog

namespace Talmud.RememberedReservation
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 3:1:5.
MODELING: Represent only the opening prospective formula. Use either prior stipulation or memory at declaration for vows. Limit voiding to this ground, which the passage distinguishes from oaths. -/

def reading (vow : Prop) (stipulated : Prop) (remembered : Prop) (voided : Prop) := voided ↔ vow ∧ (stipulated ∨ remembered)

def memoryOnly (vow : Prop) (remembered : Prop) (voided : Prop) := voided ↔ vow ∧ remembered

theorem whenMemoryIsUnnecessary (vow : Prop) (stipulated : Prop) (remembered : Prop) (voided : Prop) : reading vow stipulated remembered voided → (¬memoryOnly vow remembered voided ↔ vow ∧ stipulated ∧ ¬remembered) := by
  unfold reading memoryOnly at *
  grind

theorem failureDespiteMemory (vow : Prop) (stipulated : Prop) (remembered : Prop) (voided : Prop) : reading vow stipulated remembered voided → remembered → (¬voided ↔ ¬vow) := by
  unfold reading at *
  grind

end Talmud.RememberedReservation
