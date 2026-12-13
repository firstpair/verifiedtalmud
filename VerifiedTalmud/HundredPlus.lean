import VerifiedTalmud.Catalog

namespace Talmud.HundredPlus
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:1:7.
MODELING: Use an integral number of ticks per part, with the extra amount taken as any positive tick. Both readings concern total mixture size. -/

def whole (p : Person) (units : Nat) (total : Nat) := p=Person.eliezer ∧ 101*units≤total

def extra (p : Person) (units : Nat) (total : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ 100*units<total

theorem wholeUnits (total : Nat) : whole Person.eliezer 1 total ↔ extra «rabbi-yehoshua-b-hananyah» 1 total := by
  unfold whole extra at *
  grind

theorem firstSeparatingQuantity (units : Nat) : extra «rabbi-yehoshua-b-hananyah» units (100*units+1) ∧ ¬whole Person.eliezer units (100*units+1) ↔ 2≤units := by
  unfold whole extra at *
  grind

end Talmud.HundredPlus
