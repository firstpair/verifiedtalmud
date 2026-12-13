import VerifiedTalmud.Catalog

namespace Talmud.TableCrumbs
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 21:3:1.
MODELING: Use the strict sub-olive clause for individual crumbs. Compare individual qualification with the quantity if treated as a single crumb, without assuming that aggregation is legally required. -/

def tableCrumbs (a : Nat) (b : Nat) (olive : Nat) := a<olive ∧ b<olive

theorem criterion (a : Nat) (b : Nat) (olive : Nat) (h : tableCrumbs a b olive) : olive≤a+b ↔ olive-a≤b := by
  unfold tableCrumbs at *
  grind

theorem consequence (olive : Nat) : tableCrumbs (olive-1) (olive-1) olive ∧ olive≤olive-1+(olive-1) ↔ 2≤olive := by
  unfold tableCrumbs at *
  grind

end Talmud.TableCrumbs
