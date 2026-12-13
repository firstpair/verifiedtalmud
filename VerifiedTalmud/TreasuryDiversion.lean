import VerifiedTalmud.Catalog

namespace Talmud.TreasuryDiversion
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:5:18.
MODELING: Joshua ben Levi’s tradition gives three equal shares. Conditional illustration of what seizure by the two named men would mean if it came entirely from the treasury third. No amount or source share is specified. -/

def thirds (p : Person) (share : Nat) (total : Nat) := p=«rabbi-yehoshua-b-levi» ∧ total=3*share

def diversion (p : Person) (share : Nat) (taken : Nat) := p=«judah-b-patora» ∧ taken≤share

theorem remainingFloor (share : Nat) (taken : Nat) (total : Nat) : thirds «rabbi-yehoshua-b-levi» share total → diversion «judah-b-patora» share taken → 2*share≤total-taken := by
  unfold thirds diversion at *
  grind

theorem sharpLoss (share : Nat) (taken : Nat) (total : Nat) : thirds «rabbi-yehoshua-b-levi» share total → (total-taken=2*share ∧ diversion «judah-b-patora» share taken ↔ taken=share) := by
  unfold thirds diversion at *
  grind

end Talmud.TreasuryDiversion
