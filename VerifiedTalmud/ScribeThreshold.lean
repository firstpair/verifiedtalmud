import VerifiedTalmud.Catalog

namespace Talmud.ScribeThreshold
open Catalog

/- SOURCE: Gittin 2b:5–8.
MODELING: Rabba’s explanation is challenged by a two-witness requirement. Contrast this threshold with the one-witness safeguard under the trained-scribe explanation. -/

def scribeThreshold (p : Person) (count : Nat) (trained : Prop) := p=«rabbah-b-nachmani» ∧ (1≤count ∧ (trained ∨ 2≤count))

theorem criterion (count : Nat) : scribeThreshold «rabbah-b-nachmani» count True ∧ ¬scribeThreshold «rabbah-b-nachmani» count False ↔ count=1 := by
  unfold scribeThreshold at *
  grind

theorem consequence (count : Nat) : scribeThreshold «rabbah-b-nachmani» (count+1) True ∧ scribeThreshold «rabbah-b-nachmani» (count+1) False ↔ 0<count := by
  unfold scribeThreshold at *
  grind

end Talmud.ScribeThreshold
