import VerifiedTalmud.Catalog

namespace Talmud.MezuzahAnecdote
open Catalog

/- SOURCE: Bava Metzia 102a:2–3.
MODELING: Follow Sheshet’s placement. Read the negative anecdote as censure inconsistent with permission and restrict to the two rental cases. -/

def placement (p : Person) (first : Prop) := p=«rav-sheshet» ∧ first

def rule (first : Prop) (permitted : Prop) := permitted ↔ ¬first

def consistent (permitted : Prop) (censure : Prop) := censure → ¬permitted

theorem placementForced (first : Prop) (permitted : Prop) (censure : Prop) : rule first permitted → censure → consistent permitted censure → placement «rav-sheshet» first := by
  unfold placement rule consistent at *
  grind

theorem whyPlacementSuffices (first : Prop) (permitted : Prop) (censure : Prop) : censure → ¬consistent True censure ∧ consistent False censure ∧ (placement «rav-sheshet» first → rule first permitted → consistent permitted censure) := by
  unfold placement rule consistent at *
  grind

end Talmud.MezuzahAnecdote
