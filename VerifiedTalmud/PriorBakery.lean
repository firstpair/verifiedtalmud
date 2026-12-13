import VerifiedTalmud.Catalog

namespace Talmud.PriorBakery
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 2:3:3.
MODELING: In the second sale dispute and supporting teaching, take strict priority of the existing shop over storage as sufficient to defeat a later objection. Use the two speakers in the second case only. -/

def bar (p : Person) (shop : Nat) (store : Nat) (notice : Nat) := p=«rabbi-yonah» ∧ shop<store ∧ store≤notice

theorem laterNotice (shop : Nat) (store : Nat) (notice : Nat) (delay : Nat) : bar «rabbi-yonah» shop store notice → bar «rabbi-yonah» shop store (notice+delay) ∧ shop<notice := by
  unfold bar at *
  grind

theorem changingOpeningOrder (shop : Nat) (store : Nat) (notice : Nat) (delay : Nat) : bar «rabbi-yonah» shop store notice → (¬bar «rabbi-yonah» (shop+delay) store notice ↔ store-shop≤delay) := by
  unfold bar at *
  grind

end Talmud.PriorBakery
