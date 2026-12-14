import VerifiedTalmud.Catalog

namespace Talmud.BarrelWageCap
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:1:4.
MODELING: Compare the reported cap with the unresolved whole-payment alternative. Model a monetary cap by taking the lesser value, without deciding which property can be penalized. -/

def cap (wage : Nat) (value : Nat) := min wage value

theorem wholePayment (wage : Nat) (value : Nat) : cap wage value<value ↔ wage<value := by
  unfold cap at *
  grind

theorem valueRetained (wage : Nat) (value : Nat) : value-cap wage value=value-wage := by
  unfold cap at *
  grind

end Talmud.BarrelWageCap
