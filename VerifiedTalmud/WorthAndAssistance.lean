import VerifiedTalmud.Catalog

namespace Talmud.WorthAndAssistance
open Catalog

/- SOURCE: Yevamot 63a:3.
MODELING: Take Elazar's two branches as implications without presuming exclusive outcomes. -/

def account (p : Person) (worthy : Prop) (helps : Prop) (opposes : Prop) := p=«rabbi-elazar-b-pedat» ∧ (worthy → helps) ∧ (¬worthy → opposes)

theorem minimumConclusion (worthy : Prop) (helps : Prop) (opposes : Prop) : account «rabbi-elazar-b-pedat» worthy helps opposes → (helps ∨ opposes) ∧ (¬helps → ¬worthy ∧ opposes) := by
  unfold account at *
  grind

theorem whenTheConverseWorks (worthy : Prop) (helps : Prop) (opposes : Prop) : account «rabbi-elazar-b-pedat» worthy helps opposes → ¬(helps ∧ opposes) → (helps ↔ worthy) ∧ (opposes ↔ ¬worthy) := by
  unfold account at *
  grind

end Talmud.WorthAndAssistance
