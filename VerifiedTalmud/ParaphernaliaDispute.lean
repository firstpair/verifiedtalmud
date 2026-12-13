import VerifiedTalmud.Catalog

namespace Talmud.ParaphernaliaDispute
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 7:6:6.
MODELING: Zeira and Hila on separate property alone. Represent the disputed items in comparable nonnegative units excluding the lost ketubah. -/

def take (p : Person) (goods : Nat) (balance : Nat) := p=«rav-zera» ∧ balance=goods

def deny (p : Person) (balance : Nat) := p=«rabbi-ila-jerusalem» ∧ balance=0

theorem coincidentOutcomes (goods : Nat) (balance : Nat) : take «rav-zera» goods balance → (deny «rabbi-ila-jerusalem» balance ↔ goods=0) := by
  unfold take deny at *
  grind

theorem noIntermediate (goods : Nat) (balance : Nat) : 0<balance → balance<goods → ¬deny «rabbi-ila-jerusalem» balance ∧ ¬take «rav-zera» goods balance := by
  unfold take deny at *
  grind

end Talmud.ParaphernaliaDispute
