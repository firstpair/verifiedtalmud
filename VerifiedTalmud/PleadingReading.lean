import VerifiedTalmud.Catalog

namespace Talmud.PleadingReading
open Catalog

/- SOURCE: Sanhedrin 82b:4.
MODELING: Model Rabbi Elazar's inference from the short verb contrasted with the ordinary prayer form. PrayerOnly excludes judicial pleading by assumption. -/

def interpretation (p : Person) (shortForm : Prop) (ordinary : Prop) (pleading : Prop) := p=«rabbi-elazar-b-pedat» ∧ (shortForm ∧ ¬ordinary → pleading)

def exclusive (pleading : Prop) (prayerOnly : Prop) := prayerOnly → ¬pleading

theorem rejectionOfNarrowReading (shortForm : Prop) (ordinary : Prop) (pleading : Prop) (prayerOnly : Prop) : interpretation «rabbi-elazar-b-pedat» shortForm ordinary pleading → exclusive pleading prayerOnly → shortForm → ¬ordinary → ¬prayerOnly := by
  unfold interpretation exclusive at *
  grind

theorem costOfRetainingPrayerAlone (shortForm : Prop) (ordinary : Prop) (pleading : Prop) (prayerOnly : Prop) : interpretation «rabbi-elazar-b-pedat» shortForm ordinary pleading → exclusive pleading prayerOnly → shortForm → prayerOnly → ordinary := by
  unfold interpretation exclusive at *
  grind

end Talmud.PleadingReading
