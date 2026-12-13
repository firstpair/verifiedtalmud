import VerifiedTalmud.Catalog

namespace Talmud.GoldenChairs
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 5:1:4.
MODELING: Yehuda’s account of seventy chairs valued at twenty-five myriads each. Track partial collections at that stated price without currency conversion. -/

def valuation (p : Person) (seats : Nat) (amount : Nat) (remaining : Nat) := p=«rabbi-yehudah-b-ilai» ∧ seats+remaining=70 ∧ amount=250000*seats

theorem completeCost (seats : Nat) (amount : Nat) (remaining : Nat) : valuation «rabbi-yehudah-b-ilai» seats amount remaining → (remaining=0 ↔ amount=17500000) := by
  unfold valuation at *
  grind

theorem proportionalCost (seats : Nat) (amount : Nat) (remaining : Nat) : valuation «rabbi-yehudah-b-ilai» seats amount remaining → (8750000<amount ↔ seats>35) := by
  unfold valuation at *
  grind

end Talmud.GoldenChairs
