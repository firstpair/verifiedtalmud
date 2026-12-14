import VerifiedTalmud.Catalog

namespace Talmud.SingleFurrow
open Catalog

/- SOURCE: Pesachim 47a:8.
MODELING: Test Hisda’s reported total against a hypothetical reduction of the eight liabilities by the possibility argument. Do not supply the rest of the list or choose a resolution. -/

def original (p : Person) (retained : Nat) (removed : Nat) := p=«rav-chisda» ∧ retained+removed=8

def repaired (retained : Nat) (added : Nat) := retained+added=8

theorem replacementCount (retained : Nat) (removed : Nat) (added : Nat) : original «rav-chisda» retained removed → (repaired retained added ↔ added=removed) := by
  unfold original repaired at *
  grind

theorem singleLoss (retained : Nat) (removed : Nat) (added : Nat) : original «rav-chisda» retained removed → removed=1 → added=0 → retained=7 ∧ ¬repaired retained added := by
  unfold original repaired at *
  grind

end Talmud.SingleFurrow
