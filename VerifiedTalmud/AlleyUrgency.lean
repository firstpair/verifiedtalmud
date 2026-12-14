import VerifiedTalmud.Catalog

namespace Talmud.AlleyUrgency
open Catalog

/- SOURCE: Eruvin 61b:13–14.
MODELING: Distinguish the reports by taking Yehuda's formulation in the pre-Sabbath sense explained in the translation. Test only priority over the other resident and the additional dusk bound for the relevant act. -/

def priority (p : Person) (act : Nat) (other : Nat) := p=«rabban-gamliel» ∧ act<other

def limited (p : Person) (act : Nat) (other : Nat) (dusk : Nat) := p=«rabbi-yehudah-b-ilai» ∧ act<other ∧ act<dusk

theorem commonWindow (act : Nat) (other : Nat) (dusk : Nat) : other≤dusk → (priority «rabban-gamliel» act other ↔ limited «rabbi-yehudah-b-ilai» act other dusk) := by
  unfold priority limited at *
  grind

theorem witnessBetweenBounds (other : Nat) (dusk : Nat) : (∃ n : Nat, priority «rabban-gamliel» n other ∧ ¬limited «rabbi-yehudah-b-ilai» n other dusk) ↔ dusk<other := by
  unfold priority limited
  constructor
  · grind
  · intro h
    exact ⟨dusk, by grind⟩

end Talmud.AlleyUrgency
