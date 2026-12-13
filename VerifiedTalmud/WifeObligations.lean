import VerifiedTalmud.Catalog

namespace Talmud.WifeObligations
open Catalog

/- SOURCE: Nedarim 35b:6–8.
MODELING: Judah’s undertaking includes the wealthy assessment and other obligations. Compare two hypothetical positive expense schedules at fixed ancillary expense, without fixing actual prices. -/

def wifeObligations (p : Person) (rich : Nat) (reduced : Nat) (other : Nat) (funds : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (reduced+other≤funds ∧ funds<rich+other)

theorem criterion (rich : Nat) (reduced : Nat) (other : Nat) (funds : Nat) (h : wifeObligations «rabbi-yehudah-b-ilai» rich reduced other funds) : reduced<rich := by
  unfold wifeObligations at *
  grind

theorem consequence (rich : Nat) (reduced : Nat) (other : Nat) (funds : Nat) : wifeObligations «rabbi-yehudah-b-ilai» rich reduced other funds ↔ other≤funds ∧ reduced≤funds-other ∧ funds-other<rich := by
  unfold wifeObligations at *
  grind

end Talmud.WifeObligations
