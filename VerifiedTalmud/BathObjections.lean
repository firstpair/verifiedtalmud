import VerifiedTalmud.Catalog

namespace Talmud.BathObjections
open Catalog

/- SOURCE: Niddah 2b:2–4.
MODELING: Separate the two objections concerning the bath. Certainty here means definite retroactive impurity, so it presupposes retroactivity. -/

def shammaiConflict (p : Person) (retro : Prop) := p=Person.shammai ∧ retro

def hillelConflict (p : Person) (certain : Prop) := p=Person.hillel ∧ certain

theorem nestedChallenges (retro : Prop) (certain : Prop) : (certain → retro) → hillelConflict Person.hillel certain → shammaiConflict Person.shammai retro := by
  unfold shammaiConflict hillelConflict at *
  grind

theorem suspensionCase (retro : Prop) (certain : Prop) : (certain → retro) → (¬(shammaiConflict Person.shammai retro ↔ hillelConflict Person.hillel certain) ↔ retro ∧ ¬certain) := by
  unfold shammaiConflict hillelConflict at *
  grind

end Talmud.BathObjections
