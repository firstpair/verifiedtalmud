import VerifiedTalmud.Catalog

namespace Talmud.PurimCustom
open Catalog

/- SOURCE: Yevamot 13b:19–22.
MODELING: Lakish rejects a mere custom and then an inconspicuous difference as analogies to the public reading schedule. These tests screen proposed parallels without settling the factionalism question. -/

def parallelCase (p : Person) (binding observable idleExplanation : Prop) := p=«rabbi-shimon-b-lakish» ∧ binding ∧ observable ∧ ¬idleExplanation

theorem upgrade (o i : Prop) : parallelCase «rabbi-shimon-b-lakish» True o i ∧ ¬parallelCase «rabbi-shimon-b-lakish» False o i ↔ o ∧ ¬i := by
  unfold parallelCase at *
  grind

theorem failure (o i : Prop) : ¬parallelCase «rabbi-shimon-b-lakish» True o i ↔ ¬o ∨ i := by
  unfold parallelCase at *
  grind

end Talmud.PurimCustom
