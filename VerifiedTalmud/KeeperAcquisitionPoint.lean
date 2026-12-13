import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:1:2. Rabbi Yoḥanan requires acquisition for keepers and the subsequent example distinguishes lifting from pulling to the boundary.
MODEL: Model the acquisition ground only for an item starting inside the owner’s property, in discrete distance units.
-/
namespace Talmud.KeeperAcquisitionPoint
open Catalog

def test (v : Person) (l : Prop) (d r : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (l ∨ r≤d)

theorem criterion (d r : Nat) :
    test «rabbi-yochanan-b-napacha» True d r ∧ ¬test «rabbi-yochanan-b-napacha» False d r ↔ d<r := by
  simp [test] at * <;> grind

theorem boundary (d r k : Nat) :
    test «rabbi-yochanan-b-napacha» False (d+k) r ↔ r-d≤k := by
  simp [test] at * <;> grind

end Talmud.KeeperAcquisitionPoint
