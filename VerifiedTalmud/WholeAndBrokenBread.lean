import VerifiedTalmud.Catalog

namespace Talmud.WholeAndBrokenBread
open Catalog

/- SOURCE: Eruvin 64b:19–20.
MODELING: Compare the broad later-generation exception in Shimon's name with the qualification for whole loaves. The explanation about wages prevents inferring magical use from the mere mention of pieces. -/

def period (p : Person) (later : Prop) := p=«shimon-bar-yochai» ∧ later

def qualified (later : Prop) (whole : Prop) := later ∧ whole

def citation (whole : Prop) (wages : Prop) := ¬whole ∧ wages

theorem scopeDifference (later : Prop) (whole : Prop) : period «shimon-bar-yochai» later ∧ ¬qualified later whole ↔ later ∧ ¬whole := by
  unfold period qualified at *
  grind

theorem replyPreservesDistinction (later : Prop) (whole : Prop) (wages : Prop) : citation whole wages → period «shimon-bar-yochai» later → ¬qualified later whole ∧ ¬whole := by
  unfold period qualified citation at *
  grind

end Talmud.WholeAndBrokenBread
