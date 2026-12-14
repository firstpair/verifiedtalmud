import VerifiedTalmud.Catalog

namespace Talmud.ConcealingAndRevealing
open Catalog

/- SOURCE: Pesachim 119a:2.
MODELING: Treat the two interpretations as prescriptions for their respective subjects. Test combining them for a single subject without assuming that their domains overlap. -/

def conceal (secret : Prop) (disclose : Prop) := secret → ¬disclose

def reveal (reason : Prop) (disclose : Prop) := reason → disclose

theorem domainLimit (secret : Prop) (reason : Prop) (disclose : Prop) : conceal secret disclose → reveal reason disclose → ¬(secret ∧ reason) := by
  unfold conceal reveal at *
  grind

theorem undeterminedCases (secret : Prop) (reason : Prop) : conceal secret True ∧ reveal reason True ∧ conceal secret False ∧ reveal reason False ↔ ¬secret ∧ ¬reason := by
  unfold conceal reveal at *
  grind

end Talmud.ConcealingAndRevealing
