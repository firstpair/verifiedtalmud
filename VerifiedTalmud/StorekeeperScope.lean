import VerifiedTalmud.Catalog

namespace Talmud.StorekeeperScope
open Catalog

/- SOURCE: Nedarim 82a:5–7.
MODELING: Narrow limits the prohibition to deliveries by the husband. Assume that the available workaround defeats annulment even with the single supplier. Common is the proposed parallel construction. -/

def objection (narrow : Prop) (annul : Prop) := narrow → ¬annul

def link (narrow : Prop) (common : Prop) (firstNarrow : Prop) := common → (narrow ↔ firstNarrow)

theorem propagation (narrow : Prop) (annul : Prop) (common : Prop) (firstNarrow : Prop) : objection narrow annul → link narrow common firstNarrow → common → annul → ¬narrow ∧ ¬firstNarrow := by
  unfold objection link at *
  grind

theorem whatTheWorkaroundMisses (annul : Prop) (common : Prop) (firstNarrow : Prop) : annul → ((∃ later : Prop, objection later annul ∧ link later common firstNarrow) ↔ ¬common ∨ ¬firstNarrow) := by
  unfold objection link
  intro ha
  constructor
  · grind
  · intro h
    refine ⟨False, ?_⟩
    grind

end Talmud.StorekeeperScope
