import VerifiedTalmud.Catalog

namespace Talmud.EstateDestinations
open Catalog

/- SOURCE: Zevachim 103a:14–15.
MODELING: Use common values and no sale costs. Compare Eliezer’s maintenance proceeds with Joshua’s allocation of all fit assets to the offering side. -/

def first (p : Person) (ordinary : Nat) (males : Nat) (females : Nat) (maintenance : Nat) := p=Person.eliezer ∧ maintenance=ordinary+males+females

def second (p : Person) (ordinary : Nat) (maintenance : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ maintenance=ordinary

theorem identicalReceipts (ordinary : Nat) (males : Nat) (females : Nat) (maintenance : Nat) : first Person.eliezer ordinary males females maintenance → (second «rabbi-yehoshua-b-hananyah» ordinary maintenance ↔ males=0 ∧ females=0) := by
  unfold first second at *
  grind

theorem transferredValue (ordinary : Nat) (males : Nat) (females : Nat) (maintenance : Nat) : second «rabbi-yehoshua-b-hananyah» ordinary maintenance → ordinary+males+females-maintenance=males+females := by
  unfold second at *
  grind

end Talmud.EstateDestinations
