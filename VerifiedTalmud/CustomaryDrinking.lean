import VerifiedTalmud.Catalog

namespace Talmud.CustomaryDrinking
open Catalog

/- SOURCE: Nedarim 63b:3.
MODELING: For Yehuda’s wine case set the vow’s endpoint to customary drinking time on Passover night and compare with the end of the festival. Endpoints are excluded. -/

def intent (p : Person) (tick : Nat) (customary : Nat) := p=«rabbi-yehudah-b-ilai» ∧ tick<customary

def throughout (tick : Nat) (closeTime : Nat) := tick<closeTime

theorem periodOfDivergence (tick : Nat) (customary : Nat) (closeTime : Nat) : throughout tick closeTime ∧ ¬intent «rabbi-yehudah-b-ilai» tick customary ↔ customary≤tick ∧ tick<closeTime := by
  unfold intent throughout at *
  grind

theorem testingTheLastMoment (customary : Nat) (closeTime : Nat) : customary<closeTime → throughout (closeTime-1) closeTime ∧ ¬intent «rabbi-yehudah-b-ilai» (closeTime-1) customary := by
  unfold intent throughout at *
  grind

end Talmud.CustomaryDrinking
