import VerifiedTalmud.Catalog

namespace Talmud.CustodyProceeds
open Catalog

/- SOURCE: Bava Metzia 29b:2–3.
MODELING: Compare Rav Yosef’s provisional broad application of Tarfon to Rahava’s orphan funds with Huna’s condition as cited by Abaye. Distinguish proceeds obtained with effort and bare cash. Do not assign the broader reading to Tarfon himself. -/

def usable (p : Person) (effort untouched : Prop) :=
 p=«rav-yosef-b-chiyya» ∨ (p=«rav-huna» ∧ effort ∧ ¬untouched)
def analogy (p : Person) (untouched : Prop) := p=«rahava» ∧ untouched

theorem blocked (a b : Prop) (h : analogy «rahava» b) : usable «rav-yosef-b-chiyya» a b ∧ ¬usable «rav-huna» a b := by
  have ne : «rav-huna» ≠ «rav-yosef-b-chiyya» := by decide
  unfold usable analogy at *; grind

theorem common (a b : Prop) : usable «rav-yosef-b-chiyya» a b ∧ usable «rav-huna» a b ↔ a ∧ ¬analogy «rahava» b := by
  have ne : «rav-huna» ≠ «rav-yosef-b-chiyya» := by decide
  unfold usable analogy; grind

end Talmud.CustodyProceeds
