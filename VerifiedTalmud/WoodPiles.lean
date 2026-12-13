import VerifiedTalmud.Catalog

namespace Talmud.WoodPiles
open Catalog
set_option autoImplicit false

def piles (p : Person) (d y : Nat) := (p=«rabbi-meir» ∧ d=4 ∧ y=5) ∨ (p=«rabbi-yose-b-chalafta» ∧ d=3 ∧ y=4) ∨ (p=«rabbi-yehudah-b-ilai» ∧ d=2 ∧ y=3)

theorem increment (d y : Nat) (x : piles «rabbi-meir» d y ∨ piles «rabbi-yose-b-chalafta» d y ∨ piles «rabbi-yehudah-b-ilai» d y) : y=d+1 ∧ d≥2 := by
  unfold piles at *
  grind

theorem difference (d y a b : Nat) (h : piles «rabbi-meir» d y) (x : piles «rabbi-yehudah-b-ilai» a b) : d=a+2 ∧ y=b+2 := by
  have h1 : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  have h2 : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  have h3 : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold piles at h x
  grind

end Talmud.WoodPiles
