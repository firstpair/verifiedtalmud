import VerifiedTalmud.Catalog

namespace Talmud.SiftedWheat
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:1:4.
MODELING: Use Rav's replacement requirement for removed stones. Measure the lot and replacements by volume and assume the sifted quantity does not exceed the original. -/

def restore (p : Person) (lot : Nat) (removed : Nat) (replaced : Nat) := p=rav ∧ removed≤lot ∧ replaced=removed

def account (lot : Nat) (removed : Nat) (replaced : Nat) (finalLot : Nat) := removed≤lot ∧ finalLot=lot-removed+replaced

theorem conservationTest (lot : Nat) (removed : Nat) (replaced : Nat) (finalLot : Nat) : account lot removed replaced finalLot → (restore rav lot removed replaced ↔ lot=finalLot) := by
  unfold restore account at *
  grind

theorem shortfall (lot : Nat) (removed : Nat) (replaced : Nat) (finalLot : Nat) : account lot removed replaced finalLot → replaced<removed → finalLot<lot ∧ lot-finalLot=removed-replaced := by
  unfold account at *
  grind

end Talmud.SiftedWheat
