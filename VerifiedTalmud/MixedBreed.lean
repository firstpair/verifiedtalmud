import VerifiedTalmud.Catalog

namespace Talmud.MixedBreed
open Catalog

/- SOURCE: Bava Kamma 77b:13–14.
MODELING: Rava’s ordinary exclusion of mixed breeds is compared with the additional inclusion through the word or in the payment case. -/

def mixedBreed (p : Person) (mixed : Prop) (inclusion : Prop) := p=rava ∧ (¬mixed ∨ inclusion)

theorem criterion (mixed : Prop) : mixedBreed rava mixed True ∧ ¬mixedBreed rava mixed False ↔ mixed := by
  unfold mixedBreed at *
  grind

theorem consequence (mixed : Prop) (inclusion : Prop) (other : Prop) : mixedBreed rava mixed (inclusion ∨ other) ↔ mixedBreed rava mixed inclusion ∨ mixedBreed rava mixed other := by
  unfold mixedBreed at *
  grind

end Talmud.MixedBreed
