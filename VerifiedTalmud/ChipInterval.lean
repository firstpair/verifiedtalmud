import VerifiedTalmud.Catalog

namespace Talmud.ChipInterval
open Catalog

/- SOURCE: Sotah 4a:20.
MODELING: Leave Ashi’s question open. Assume the tight chip takes no less time. Meeting the benchmark includes equality. -/

def uncertain (p : Person) (tight : Nat) (loose : Nat) (elapsed : Nat) := p=«rav-ashi» ∧ loose≤tight ∧ (¬(tight≤elapsed ↔ loose≤elapsed))

theorem consequentialInterval (tight : Nat) (loose : Nat) (elapsed : Nat) : loose≤tight → (uncertain «rav-ashi» tight loose elapsed ↔ loose≤elapsed ∧ elapsed<tight) := by
  unfold uncertain at *
  grind

theorem howMuchMore (tight : Nat) (loose : Nat) (elapsed : Nat) : uncertain «rav-ashi» tight loose elapsed → ∀ d : Nat, ¬uncertain «rav-ashi» tight loose (elapsed+d) ↔ tight-elapsed≤d := by
  unfold uncertain at *
  grind

end Talmud.ChipInterval
