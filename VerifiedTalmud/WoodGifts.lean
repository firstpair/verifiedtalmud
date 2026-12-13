import VerifiedTalmud.Catalog
/-! Jerusalem Talmud Taanit 4:4:1. Three named houses in Av.
The family head is a key to the house, not a claim of personal attendance. -/
namespace Talmud.WoodGifts
open Catalog

def duty (p : Person) (d : Nat) :=
  (p = «jonadab-the-son-of-rechab» ∧ d = 7) ∨ (p = «senaah-b-benjamin» ∧ d = 10) ∨ (p = «pahat-moab» ∧ d = 20)
theorem middle (p : Person) (d : Nat) :
    duty p d ∧ 7 < d ∧ d < 20 ↔ p = «senaah-b-benjamin» ∧ d = 10 := by
  unfold duty
  grind
theorem span (a b : Nat) (h : duty «jonadab-the-son-of-rechab» a) (g : duty «pahat-moab» b) : b = a + 13 := by
  have : «jonadab-the-son-of-rechab» ≠ «pahat-moab» := by decide
  have : «jonadab-the-son-of-rechab» ≠ «senaah-b-benjamin» := by decide
  have : «pahat-moab» ≠ «senaah-b-benjamin» := by decide
  unfold duty at *
  grind
theorem doubleDay (p : Person) (d : Nat) (h : duty p d) :
    duty «pahat-moab» (2*d) ↔ p = «senaah-b-benjamin» := by
  have : «jonadab-the-son-of-rechab» ≠ «senaah-b-benjamin» := by decide
  have : «pahat-moab» ≠ «senaah-b-benjamin» := by decide
  have : «jonadab-the-son-of-rechab» ≠ «pahat-moab» := by decide
  unfold duty at *
  grind

end Talmud.WoodGifts
