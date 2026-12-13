import VerifiedTalmud.Catalog
/-! 71a:1-71b:1. For a two-animal instance of the mixture, model the instruction to use the value of the better animal. Prices are in whole units. -/
namespace Talmud.ValueOfBestAnimal
open Catalog

def cost (a b : Nat) := max a b

theorem covers (a b : Nat) :
    a ≤ cost a b ∧ b ≤ cost a b := by
  unfold cost
  omega

theorem least (a b x : Nat) :
    cost a b ≤ x ↔ a ≤ x ∧ b ≤ x := by
  unfold cost
  omega

end Talmud.ValueOfBestAnimal
