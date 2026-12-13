import VerifiedTalmud.Catalog
/-! 1:6:2. SOURCE the argument from omission concerns the pair of ordinary and village dogs. MODELING two classifications, domestic versus wild, for this pair alone. -/
namespace Talmud.DogClassifications
open Catalog

def contrast (p : Person) (domestic ruralDomestic : Prop) :=
  (p = «rabbi-meir» ↔ ¬ (domestic ↔ ruralDomestic))

theorem fixedFirst (r : Prop) : contrast «rabbi-meir» True r ↔ ¬ r := by simp [contrast]

theorem exchange (a b : Prop) : contrast «rabbi-meir» a b ↔ contrast «rabbi-meir» b a := by
  simp [contrast,iff_comm]

theorem notEnough : contrast «rabbi-meir» True False ∧ contrast «rabbi-meir» False True := by simp [contrast]

end Talmud.DogClassifications
