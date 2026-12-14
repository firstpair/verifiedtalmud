import VerifiedTalmud.Catalog

namespace Talmud.MissingThreshold
open Catalog
set_option autoImplicit false

def cutoff (p : Person) (y o n : Nat) := p=«rabbi-yannai» ∧ o≤y ∨ p=«rabbi-yochanan-b-napacha» ∧ n≤y

theorem disagreement (y o n : Nat) (h : o<n) : ¬(cutoff «rabbi-yannai» y o n ↔ cutoff «rabbi-yochanan-b-napacha» y o n) ↔ o≤y ∧ y<n := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold cutoff at *
  grind

theorem endpoint (o n : Nat) (h : o<n) : cutoff «rabbi-yannai» o o n ∧ ¬cutoff «rabbi-yochanan-b-napacha» o o n ∧ cutoff «rabbi-yochanan-b-napacha» n o n := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold cutoff at *
  grind

end Talmud.MissingThreshold
