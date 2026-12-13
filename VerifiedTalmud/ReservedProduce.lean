import VerifiedTalmud.Catalog

namespace Talmud.ReservedProduce
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 18:1:7.
MODELING: Model Zeira's conditional tevel by designating a positive part and consuming exactly the balance. No fixed rate specified. -/

def allocation (p : Person) (total : Nat) (reserved : Nat) (eaten : Nat) := p=«rav-zera» ∧ 0<reserved ∧ reserved<total ∧ total=reserved+eaten

theorem minimumLot (total : Nat) (reserved : Nat) (eaten : Nat) : allocation «rav-zera» total reserved eaten → 2≤total ∧ 0<eaten ∧ eaten<total := by
  unfold allocation at *
  grind

theorem costOfReservation (total : Nat) (reserved : Nat) (eaten : Nat) : allocation «rav-zera» total reserved eaten → ∀ r e : Nat, allocation «rav-zera» total r e → (reserved<r ↔ e<eaten) := by
  unfold allocation at *
  grind

end Talmud.ReservedProduce
