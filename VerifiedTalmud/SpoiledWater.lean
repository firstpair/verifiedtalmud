import VerifiedTalmud.Catalog

namespace Talmud.SpoiledWater
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:3:5.
MODELING: Take נותנין טעם as imparting taste, distinct from the later description of bad smell. Test a proposed application of Meir’s ban to the permitted cistern water. The alternative reports are not harmonized. -/

def meir (p : Person) (flavor : Prop) (allowed : Prop) := p=«rabbi-meir» ∧ (flavor → ¬allowed)

def water (spoils : Prop) (allowed : Prop) := spoils ∧ allowed

theorem neededDistinction (flavor : Prop) (spoils : Prop) (allowed : Prop) : meir «rabbi-meir» flavor allowed → water spoils allowed → ¬flavor ∧ ¬(spoils → flavor) := by
  unfold meir water at *
  grind

theorem contrastWithTheSages (flavor : Prop) (spoils : Prop) (allowed : Prop) : water spoils allowed → flavor → (flavor ∧ spoils → allowed) ∧ ¬meir «rabbi-meir» flavor allowed := by
  unfold meir water at *
  grind

end Talmud.SpoiledWater
