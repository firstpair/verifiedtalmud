import VerifiedTalmud.Catalog

namespace Talmud.OliveDream
open Catalog

/- SOURCE: Berakhot 56a:7.
MODELING: Represent the opening about trees as favorable and the ending about the lost use of oil as unfavorable. Test whether a single verse alone determines the selection. -/

def firstReading (p : Person) (opening : Prop) := p=abaye ∧ opening

def secondReading (p : Person) (opening : Prop) := p=rava ∧ ¬opening

def tone (opening : Prop) (favorable : Prop) := favorable ↔ opening

theorem verseAloneFails (opening : Prop) : ¬(firstReading abaye opening ∧ secondReading rava opening) := by
  unfold firstReading secondReading at *
  grind

theorem differenceOfTone (opening : Prop) (favorable : Prop) : firstReading abaye opening → tone opening favorable → ∀ x y : Prop, secondReading rava x → tone x y → ¬(favorable ↔ y) := by
  unfold firstReading secondReading tone at *
  grind

end Talmud.OliveDream
