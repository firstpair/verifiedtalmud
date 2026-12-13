import VerifiedTalmud.Catalog

namespace Talmud.BalsamDuration
open Catalog

/- SOURCE: Shabbat 25b:7.
MODELING: Rabba’s concern about drawing on fragrant oil. Use common burn-time units for the translation’s duration gloss, without assuming actual withdrawal. -/

def scenario (p : Person) (stock : Nat) (taken : Nat) (remaining : Nat) := p=«rabbah-b-nachmani» ∧ taken+remaining=stock

theorem durationTest (stock : Nat) (taken : Nat) (remaining : Nat) : scenario «rabbah-b-nachmani» stock taken remaining → (remaining<stock ↔ 0<taken) := by
  unfold scenario at *
  grind

theorem distinctRisks (stock : Nat) (taken : Nat) (remaining : Nat) (other : Nat) (finalQty : Nat) : scenario «rabbah-b-nachmani» stock taken remaining → scenario «rabbah-b-nachmani» stock other finalQty → taken<other → finalQty<remaining := by
  unfold scenario at *
  grind

end Talmud.BalsamDuration
