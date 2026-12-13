import VerifiedTalmud.Catalog

namespace Talmud.MeishanWidth
open Catalog

/- SOURCE: Shabbat 101a:2.
MODELING: For Rav Huna’s Meishan boats retain the other premises, using the first depth above the bottom where the width reaches four handbreadths. Filling is assumed sufficient in the specified alternative. -/

def restricted (p : Person) (rise : Nat) (filled : Prop) :=
 p=«rav-huna» ∧ ¬filled ∧ ¬(rise<3)

theorem fill (r : Nat) : restricted «rav-huna» r False ∧ ¬restricted «rav-huna» r True ↔ 3≤r := by
  unfold restricted at *
  grind

theorem step (r : Nat) (f : Prop) : ¬restricted «rav-huna» r f ∧ restricted «rav-huna» (r+1) f ↔ r=2 ∧ ¬f := by
  unfold restricted at *
  grind

end Talmud.MeishanWidth
