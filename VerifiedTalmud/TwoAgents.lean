import VerifiedTalmud.Catalog

namespace Talmud.TwoAgents
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:1:4–5.
MODELING: Compare Rav's ban on appointing a recipient from the husband's agent with the cited recognition of transmission via agents. Keep the act of appointment distinct from a valid transfer through an existing agency. -/

def restriction (p : Person) (husbandAgent : Prop) (wifeAgent : Prop) (appointment : Prop) := p=rav ∧ (husbandAgent ∧ wifeAgent → ¬appointment)

def cited (husbandAgent : Prop) (wifeAgent : Prop) (transfer : Prop) := husbandAgent ∧ wifeAgent ∧ transfer

theorem necessaryDistinction (husbandAgent : Prop) (wifeAgent : Prop) (appointment : Prop) (transfer : Prop) : restriction rav husbandAgent wifeAgent appointment → cited husbandAgent wifeAgent transfer → ¬(transfer → appointment) := by
  unfold restriction cited at *
  grind

theorem outsideTheCombination (husbandAgent : Prop) (wifeAgent : Prop) (appointment : Prop) : restriction rav husbandAgent wifeAgent appointment → appointment → ¬(husbandAgent ∧ wifeAgent) ∧ restriction rav True False True ∧ restriction rav False True True := by
  unfold restriction at *
  grind

end Talmud.TwoAgents
