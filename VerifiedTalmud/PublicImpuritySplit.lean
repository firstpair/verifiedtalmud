import VerifiedTalmud.Catalog

namespace Talmud.PublicImpuritySplit
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:6:1.
MODELING: Model the two stated communal grounds and the ordinary minority case. Hold priestly fitness fixed for the minority comparison and leave ties undecided. -/

def communal (impure : Nat) (pure : Nat) (priests : Prop) := pure<impure ∨ (priests ∧ impure=0)

def divided (impure : Nat) (pure : Nat) := 0<impure ∧ impure<pure

theorem casesExcluded (impure : Nat) (pure : Nat) (priests : Prop) : divided impure pure → ¬communal impure pure priests := by
  unfold communal divided at *
  grind

theorem tieGap (impure : Nat) (pure : Nat) (priests : Prop) : 0<impure → (¬communal impure pure priests ∧ ¬divided impure pure ↔ impure=pure) := by
  unfold communal divided at *
  grind

end Talmud.PublicImpuritySplit
