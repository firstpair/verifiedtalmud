import VerifiedTalmud.Catalog

namespace Talmud.DivorcedAgents
open Catalog

/- SOURCE: Ketubot 28a:6–7.
MODELING: Rava’s first report places a go-between for familiar former betrotheds. In the other report Rav Adda appeals to familiarity to challenge the omission. Test the objection rather than harmonizing events. -/

def divorcedAgents (p : Person) (familiar : Prop) (intermediary : Prop) := p=rava ∧ (familiar → intermediary)

theorem criterion (familiar : Prop) (intermediary : Prop) : ¬divorcedAgents rava familiar intermediary ↔ familiar ∧ ¬intermediary := by
  unfold divorcedAgents at *
  grind

theorem consequence (familiar : Prop) : divorcedAgents rava familiar False ↔ ¬familiar := by
  unfold divorcedAgents at *
  grind

end Talmud.DivorcedAgents
