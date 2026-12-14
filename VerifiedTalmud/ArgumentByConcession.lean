import VerifiedTalmud.Catalog

namespace Talmud.ArgumentByConcession
open Catalog

/- SOURCE: Shevuot 22b:3–5.
MODELING: Read Meir’s comparison as denying aggregation on his opponents’ assumption. Separate possible misuse from actual aggregation. -/

def personal (p : Person) (misuse : Prop) := p=«rabbi-meir» ∧ ¬misuse

def argument (p : Person) (misuse : Prop) (combine : Prop) := p=«rabbi-meir» ∧ (misuse → ¬combine)

theorem compatibility (misuse : Prop) : personal «rabbi-meir» misuse → ∀ c : Prop, argument «rabbi-meir» misuse c := by
  unfold personal argument at *
  grind

theorem pointOfDispute (misuse : Prop) (combine : Prop) : ¬argument «rabbi-meir» misuse combine ↔ misuse ∧ combine := by
  unfold argument at *
  grind

end Talmud.ArgumentByConcession
