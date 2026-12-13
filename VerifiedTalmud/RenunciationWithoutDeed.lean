import VerifiedTalmud.Catalog

namespace Talmud.RenunciationWithoutDeed
open Catalog

/- SOURCE: Yevamot 48a:4.
MODELING: Shmuel's case concerns relinquishment that removes authority. Test whether the ensuing freedom can be explained by a rule requiring a separate release document. Deed denotes actual possession, not a requirement. -/

def account (p : Person) (relinquished : Prop) (authority : Prop) (free : Prop) := p=«shmuel-(amora)» ∧ (relinquished → ¬authority) ∧ (¬authority → free)

def requirement (free : Prop) (deed : Prop) := free → deed

theorem conflictWithNecessity (relinquished : Prop) (authority : Prop) (free : Prop) (deed : Prop) : account «shmuel-(amora)» relinquished authority free → relinquished → (requirement free deed ↔ deed) := by
  unfold account requirement at *
  grind

theorem insufficientNegativeEvidence (relinquished : Prop) (authority : Prop) (free : Prop) : account «shmuel-(amora)» relinquished authority free → ¬free → authority ∧ ¬relinquished := by
  unfold account at *
  grind

end Talmud.RenunciationWithoutDeed
