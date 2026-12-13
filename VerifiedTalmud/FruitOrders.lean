import VerifiedTalmud.Catalog

namespace Talmud.FruitOrders
open Catalog

/- SOURCE: Berakhot 41a:6.
MODELING: The assignment of scopes to Ammi and Isaac Nappaha is left open. Hold apart personal preference and the seven species. Compare scope only. -/

def disputed (p : Person) (ammiWide same : Prop) := (p=«rabbi-ammi» ∧ (ammiWide ∨ same)) ∨ (p=«rabbi-yitzhak-nappaha» ∧ (¬ammiWide ∨ same))

theorem common (a s : Prop) : disputed «rabbi-ammi» a s ∧ disputed «rabbi-yitzhak-nappaha» a s ↔ s := by
  have ne : «rabbi-ammi» ≠ «rabbi-yitzhak-nappaha» := by decide
  unfold disputed; grind

theorem sensitive (s : Prop) : disputed «rabbi-ammi» True s ∧ ¬disputed «rabbi-ammi» False s ↔ ¬s := by
  have ne : «rabbi-ammi» ≠ «rabbi-yitzhak-nappaha» := by decide
  unfold disputed; grind

end Talmud.FruitOrders
