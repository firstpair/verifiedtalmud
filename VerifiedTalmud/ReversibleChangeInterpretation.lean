import VerifiedTalmud.Catalog

namespace Talmud.ReversibleChangeInterpretation
open Catalog

/- SOURCE: Shabbat 74b:4.
MODELING: Rabba bar Rav Huna's pitch case defeats a permanence requirement for the change discussed. Hardens denotes a return to the initial condition. -/

def process (p : Person) (softens : Prop) (hardens : Prop) := p=«rabbah-b-rav-huna» ∧ softens ∧ hardens

def permanent (softens : Prop) (lasting : Prop) := softens ∧ lasting

def reversal (hardens : Prop) (lasting : Prop) := hardens → ¬lasting

theorem counterexample (softens : Prop) (hardens : Prop) (lasting : Prop) : process «rabbah-b-rav-huna» softens hardens → reversal hardens lasting → ¬permanent softens lasting := by
  unfold process permanent reversal at *
  grind

theorem distinguishingPoint (softens : Prop) (hardens : Prop) (lasting : Prop) : reversal hardens lasting → softens → (process «rabbah-b-rav-huna» softens hardens ∧ ¬permanent softens lasting ↔ hardens) := by
  unfold process permanent reversal at *
  grind

end Talmud.ReversibleChangeInterpretation
