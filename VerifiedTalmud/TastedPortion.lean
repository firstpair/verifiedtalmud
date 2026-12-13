import VerifiedTalmud.Catalog

namespace Talmud.TastedPortion
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:1:12.
MODELING: Use the example with one olive of wine in a larger dish. Contrast Zeira's whole dish test and the combined-volume test in that example. -/

def whole (p : Person) (dish : Nat) (eaten : Nat) := p=«rav-zera» ∧ dish≤eaten

def combined (eaten : Nat) (olive : Nat) := olive≤eaten

theorem gapBetweenMeasures (dish : Nat) (eaten : Nat) (olive : Nat) : combined eaten olive ∧ ¬whole «rav-zera» dish eaten ↔ olive≤eaten ∧ eaten<dish := by
  unfold whole combined at *
  grind

theorem lastPartialServing (dish : Nat) (olive : Nat) : dish>0 → (combined (dish-1) olive ∧ ¬whole «rav-zera» dish (dish-1) ↔ olive<dish) := by
  unfold whole combined at *
  grind

end Talmud.TastedPortion
