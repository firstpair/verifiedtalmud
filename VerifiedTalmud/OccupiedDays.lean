import VerifiedTalmud.Catalog

namespace Talmud.OccupiedDays
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:1:4.
MODELING: Abun’s exposition applied to a schedule in which each day falls exclusively in one of the two stated categories. No mixed day inferred. -/

def days (p : Person) (total : Nat) (living : Nat) (dead : Nat) := p=«rabbi-abun-jerusalem» ∧ total=living+dead

theorem universalQualification (total : Nat) (living : Nat) (dead : Nat) : days «rabbi-abun-jerusalem» total living dead → (total=living ↔ dead=0) := by
  unfold days at *
  grind

theorem extensionInvariant (total : Nat) (living : Nat) (dead : Nat) (later : Nat) : days «rabbi-abun-jerusalem» total living dead → total+later-(living+later)=dead := by
  unfold days at *
  grind

end Talmud.OccupiedDays
