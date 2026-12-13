import VerifiedTalmud.Catalog

namespace Talmud.InnerGoatScope
open Catalog

/- SOURCE: Shevuot 10a:14–16.
MODELING: Meir’s shared atonement does not extend to the inner goat. Classify requests by counts from the shared and exclusive classes. Test whether one category can cover the request. -/

def singleClass (p : Person) (shared : Nat) (inner : Nat) := p=«rabbi-meir» ∧ (shared=0 ∨ inner=0)

theorem criterion (shared : Nat) (inner : Nat) : ¬singleClass «rabbi-meir» shared inner ↔ shared>0 ∧ inner>0 := by
  unfold singleClass at *
  grind

theorem consequence (shared : Nat) (inner : Nat) : singleClass «rabbi-meir» shared inner ∧ ¬singleClass «rabbi-meir» shared (inner+1) ↔ 0<shared ∧ inner=0 := by
  unfold singleClass at *
  grind

end Talmud.InnerGoatScope
