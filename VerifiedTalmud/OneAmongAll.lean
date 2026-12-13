import VerifiedTalmud.Catalog

namespace Talmud.OneAmongAll
open Catalog

/- SOURCE: Sanhedrin 81a:10–11.
MODELING: Gamliel’s initial worry compared with Akiva’s reply. Count fulfilled items out of a nonempty list and test these readings only. -/

def passes (p : Person) (allItems : Nat) (done : Nat) :=
 (p=«rabban-gamliel» ∧ (done=allItems)) ∨ (p=Person.akiva ∧ (0<done))

theorem contrast (allItems : Nat) (done : Nat) : done≤allItems → (passes Person.akiva allItems done ∧ ¬passes «rabban-gamliel» allItems done ↔ 0<done ∧ done<allItems) := by
  have ne : «rabban-gamliel» ≠ Person.akiva := by decide
  unfold passes; grind

theorem intersection (allItems : Nat) (done : Nat) : allItems=1 → done≤allItems → (passes «rabban-gamliel» allItems done ↔ passes Person.akiva allItems done) := by
  have ne : «rabban-gamliel» ≠ Person.akiva := by decide
  unfold passes; grind

end Talmud.OneAmongAll
