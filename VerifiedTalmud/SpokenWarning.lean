import VerifiedTalmud.Catalog

namespace Talmud.SpokenWarning
open Catalog

/- SOURCE: Sotah 5b:6.
MODELING: Abaye distinguishes warning about seclusion from warning about speech. Sufficient time is a fixed threshold for the stated consequence, with other prerequisites fixed. -/

def barred (p : Person) (warn : Prop) (secluded : Prop) (time : Nat) (needed : Nat) := p=abaye ∧ (warn ∧ secluded ∧ needed≤time)

theorem criterion (warn : Prop) (secluded : Prop) (time : Nat) (needed : Nat) : ¬barred abaye warn secluded time needed ∧ barred abaye warn secluded (time+1) needed ↔ warn ∧ secluded ∧ needed=time+1 := by
  unfold barred at *
  grind

theorem consequence (secluded : Prop) (time : Nat) (needed : Nat) : (barred abaye True secluded time needed ↔ barred abaye False secluded time needed) ↔ ¬secluded ∨ time<needed := by
  unfold barred at *
  grind

end Talmud.SpokenWarning
