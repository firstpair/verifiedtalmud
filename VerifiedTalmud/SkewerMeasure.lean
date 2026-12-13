import VerifiedTalmud.Catalog

namespace Talmud.SkewerMeasure
open Catalog

/- SOURCE: Beitzah 28b:10–11.
MODELING: Huna’s restriction via Hiyya bar Ashi. Measure the residual food and a positive olive bulk in the same units. The competing view permits even with no meat. Test the quantity ground only. -/

def sufficient (p : Person) (meat : Nat) (olive : Nat) := p=«rav-huna» ∧ (olive≤meat)

theorem criterion (meat : Nat) (olive : Nat) : ¬sufficient «rav-huna» meat olive ∧ sufficient «rav-huna» (meat+1) olive ↔ meat+1=olive := by
  unfold sufficient at *
  grind

theorem consequence (meat : Nat) (olive : Nat) : sufficient «rav-huna» (3*meat) (3*olive) ↔ sufficient «rav-huna» meat olive := by
  unfold sufficient at *
  grind

end Talmud.SkewerMeasure
