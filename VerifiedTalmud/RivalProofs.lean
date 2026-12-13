import VerifiedTalmud.Catalog

namespace Talmud.RivalProofs
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 6:2:4.
MODELING: Compare the opening evidence preferences, testing a failed deed against possession. Treat reliance on that deed as defeating independent possession per the later qualification. -/

def document (p : Person) (deed : Prop) := p=rabi ∧ deed

def holding (p : Person) (deed : Prop) (possession : Prop) (dependent : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ possession ∧ (dependent → deed)

theorem independentAdvantage (deed : Prop) (possession : Prop) (dependent : Prop) : holding «rabban-shimon-b-gamliel-(ii)» deed possession dependent ∧ ¬document rabi deed ↔ possession ∧ ¬dependent ∧ ¬deed := by
  unfold document holding at *
  grind

theorem deedAdvantage (deed : Prop) (possession : Prop) (dependent : Prop) : document rabi deed ∧ ¬holding «rabban-shimon-b-gamliel-(ii)» deed possession dependent ↔ deed ∧ ¬possession := by
  unfold document holding at *
  grind

end Talmud.RivalProofs
