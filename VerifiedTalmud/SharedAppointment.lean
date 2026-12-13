import VerifiedTalmud.Catalog

namespace Talmud.SharedAppointment
open Catalog

/- SOURCE: Pesachim 66a:3–5.
MODELING: The calculation follows the English explanation of Hillel’s comparison, counting two daily and two additional offerings per Sabbath. Leave the number of Sabbaths as input. The two arguments for Passover are modeled as alternative sufficient grounds at this stage. -/

def number (p : Person) (weeks : Nat) :=
  if p=Person.hillel then 2*weeks+2*weeks else 0
def proof (p : Person) (daily analogy stronger : Prop) :=
  p=Person.hillel ∧ ((daily ∧ analogy) ∨ (daily ∧ stronger))

theorem minimum (w : Nat) :
    200 < number Person.hillel w ↔ 51 ≤ w := by
  simp [number]
  omega

theorem omitAdditional (w : Nat) :
    (200 < number Person.hillel w ∧ 2*w≤200) ↔ 51≤w ∧ w≤100 := by
  rw [minimum]
  omega

theorem commonPremise (d a s : Prop) :
    proof Person.hillel d a s ↔ d ∧ (a ∨ s) := by
  unfold proof
  grind

end Talmud.SharedAppointment
