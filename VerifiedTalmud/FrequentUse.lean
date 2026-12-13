import VerifiedTalmud.Catalog

namespace Talmud.FrequentUse
open Catalog
set_option autoImplicit false

def enough (p : Person) (n l f : Nat) (b : Prop) := p=«abaye» ∧ (l≤n ∨ b ∧ f≤n)

theorem gap (n l f : Nat) : (enough «abaye» n l f True ∧ ¬enough «abaye» n l f False) ↔ f≤n ∧ n<l := by
  unfold enough at *
  grind

theorem invisible (l f : Nat) (x : l≤f) (n : Nat) : enough «abaye» n l f True ↔ enough «abaye» n l f False := by
  unfold enough at *
  grind

end Talmud.FrequentUse
