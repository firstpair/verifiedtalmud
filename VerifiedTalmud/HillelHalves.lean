import VerifiedTalmud.Catalog

namespace Talmud.HillelHalves
open Catalog

/- SOURCE: Yoma 35b:7.
MODELING: Hillel’s customary equal split expressed in arbitrary divisible monetary units. No assumption that the usual income was available on the exceptional day. -/

def budget (p : Person) (wage : Nat) (guard : Nat) (house : Nat) := p=Person.hillel ∧ wage=guard+house ∧ guard=house

theorem determineHouseholdShare (wage : Nat) (guard : Nat) (house : Nat) : budget Person.hillel wage guard house → 2*house=wage ∧ 2*guard=wage := by
  unfold budget at *
  grind

theorem noIncome (wage : Nat) (guard : Nat) (house : Nat) : budget Person.hillel wage guard house → (guard=0 ↔ wage=0 ∧ house=0) := by
  unfold budget at *
  grind

end Talmud.HillelHalves
