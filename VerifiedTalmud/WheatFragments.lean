import VerifiedTalmud.Catalog

namespace Talmud.WheatFragments
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:1:16.
MODELING: Model the cooked bread alternatives using Rav’s reported inclusive olive minimum for surviving pieces. Assume a single representative piece and no competing criteria. -/

def rule (p : Person) (piece : Nat) (olive : Nat) (count : Nat) := p=rav ∧ (olive≤piece → count=3) ∧ (piece<olive → count=1)

theorem inverseObservation (piece : Nat) (olive : Nat) (count : Nat) : rule rav piece olive count → (1<count ↔ count=3 ∧ olive≤piece) := by
  unfold rule at *
  grind

theorem sensitivity (piece : Nat) (olive : Nat) (count : Nat) : rule rav piece olive count → ∀ n : Nat, rule rav (piece+1) olive n → (n≠count ↔ piece+1=olive) := by
  unfold rule at *
  grind

end Talmud.WheatFragments
