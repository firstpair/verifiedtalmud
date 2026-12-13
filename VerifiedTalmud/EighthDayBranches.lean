import VerifiedTalmud.Catalog

namespace Talmud.EighthDayBranches
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 1:1:15.
MODELING: Pair the eighth-day answers as proposed by Rabbi Hanin. Track the two offered explanations necessary for the negative branch without making either explanation exclusive. -/

def pairing (anointed : Prop) (dismantled : Prop) := (anointed → dismantled) ∧ (¬anointed → ¬dismantled)

def answers (anointed : Prop) (dismantled : Prop) (bloodOnly : Prop) (asIf : Prop) := (¬anointed → asIf) ∧ (¬dismantled → bloodOnly)

theorem costOfDenial (anointed : Prop) (dismantled : Prop) (bloodOnly : Prop) (asIf : Prop) : pairing anointed dismantled → answers anointed dismantled bloodOnly asIf → ¬dismantled → asIf ∧ bloodOnly ∧ ¬anointed := by
  unfold pairing answers at *
  grind

theorem oneLiteralCommitment (anointed : Prop) (dismantled : Prop) (bloodOnly : Prop) (asIf : Prop) : pairing anointed dismantled → answers anointed dismantled bloodOnly asIf → ¬(asIf ∧ bloodOnly) → anointed ∧ dismantled := by
  unfold pairing answers at *
  grind

end Talmud.EighthDayBranches
