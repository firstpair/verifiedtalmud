import VerifiedTalmud.Catalog

namespace Talmud.GirdingRange
open Catalog

/- SOURCE: Zevachim 18b:20.
MODELING: Abaye’s discussion gives two exclusions. Count only positions surviving both, without supplying the positive placement on the following page. -/

def possible (p : Person) (low : Nat) (high : Nat) (position : Nat) := p=abaye ∧ ¬(position<low) ∧ ¬(high<position)

theorem availableRange (low : Nat) (high : Nat) (position : Nat) : possible abaye low high position → low≤high := by
  unfold possible at *
  grind

theorem exitCondition (low : Nat) (high : Nat) (position : Nat) : possible abaye low high position → (¬possible abaye low high (position+1) ↔ position=high) := by
  unfold possible at *
  grind

end Talmud.GirdingRange
