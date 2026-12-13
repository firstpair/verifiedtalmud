import VerifiedTalmud.Catalog

namespace Talmud.WholeCommandment
open Catalog

/- SOURCE: Horayot 4a:10.
MODELING: Nahman bar Yitzhak’s singular reading compares a partial annulment within one commandment with partiality across two. Assume positive sizes. -/

def single (p : Person) (portion : Nat) (size : Nat) := p=«rav-nahman-b-yitzhak» ∧ 0<portion ∧ portion<size

def plural (portion : Nat) (size : Nat) (second : Nat) := 0<portion ∧ portion<size+second

theorem wholeCase (size : Nat) (second : Nat) : 0<size → 0<second → plural size size second ∧ ¬single «rav-nahman-b-yitzhak» size size := by
  unfold single plural at *
  grind

theorem agreementBelowBoundary (portion : Nat) (size : Nat) (second : Nat) : single «rav-nahman-b-yitzhak» portion size → plural portion size second := by
  unfold single plural at *
  grind

end Talmud.WholeCommandment
