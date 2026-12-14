import VerifiedTalmud.Catalog

namespace Talmud.OwnerImpurityWindow
open Catalog

/- SOURCE: Pesachim 82b:15–16.
MODELING: Contrast the corrected report with Yohanan regarding the scope of disagreement. Simultaneity is left out of both windows. -/

def early (onset : Nat) (rite : Nat) := onset<rite

def broad (p : Person) (onset : Nat) (rite : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (onset<rite ∨ rite<onset)

theorem separatingCases (onset : Nat) (rite : Nat) : broad «rabbi-yochanan-b-napacha» onset rite ∧ ¬early onset rite ↔ rite<onset := by
  unfold early broad at *
  grind

theorem shiftingOnset (onset : Nat) (rite : Nat) : early onset rite → ∀ n : Nat, rite-onset<n → broad «rabbi-yochanan-b-napacha» (onset+n) rite ∧ ¬early (onset+n) rite := by
  unfold early broad at *
  grind

end Talmud.OwnerImpurityWindow
