import VerifiedTalmud.Catalog

namespace Talmud.FitnessAndAcceptance
open Catalog

/- SOURCE: Zevachim 11b:10–11.
MODELING: Compare acceptance across clauses with fitness held common. Last concerns the firstborn example. -/

def analogy (first : Prop) (last : Prop) := last ↔ first

def known (last : Prop) (fit : Prop) := fit ∧ ¬last

theorem needForParallel (first : Prop) (last : Prop) (fit : Prop) : known last fit → (analogy first last ↔ ¬first) := by
  unfold analogy known at *
  grind

theorem independentClauses (last : Prop) (fit : Prop) : known last fit → ¬analogy True last ∧ analogy False last := by
  unfold analogy known at *
  grind

end Talmud.FitnessAndAcceptance
