import VerifiedTalmud.Catalog

namespace Talmud.PerfumeExemptionReading
open Catalog
set_option autoImplicit false

def explanation (p : Person) (s x n : Prop) := p=«shimon-bar-yochai» ∧ ((s ∧ ¬x → n) ∧ (x → n))

theorem distinguish (s x n : Prop) (a : explanation «shimon-bar-yochai» s x n) (b : ¬n) : ¬x ∧ ¬s := by
  unfold explanation at *
  grind

theorem uncertain : explanation «shimon-bar-yochai» True False True ∧ explanation «shimon-bar-yochai» False True True ∧ explanation «shimon-bar-yochai» True True True := by
  unfold explanation at *
  grind

end Talmud.PerfumeExemptionReading
