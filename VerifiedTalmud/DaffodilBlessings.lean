import VerifiedTalmud.Catalog

namespace Talmud.DaffodilBlessings
open Catalog

/- SOURCE: Berakhot 43b:2.
MODELING: Parenthesized attribution to Mesharshiya for daffodils. Combine with Sheshet’s violets, counting one independent blessing per occasion. -/

def schedule (p : Person) (garden : Nat) (field : Nat) (violets : Nat) (herbs : Nat) (trees : Nat) := p=«rav-sheshet» ∧ herbs=field+violets ∧ trees=garden

theorem recoverField (garden : Nat) (field : Nat) (violets : Nat) (herbs : Nat) (trees : Nat) : schedule «rav-sheshet» garden field violets herbs trees → herbs-violets=field := by
  unfold schedule at *
  grind

theorem equalGroups (garden : Nat) (field : Nat) (violets : Nat) (herbs : Nat) (trees : Nat) : schedule «rav-sheshet» garden field violets herbs trees → (trees=herbs ↔ 2*garden=garden+field+violets) := by
  unfold schedule at *
  grind

end Talmud.DaffodilBlessings
