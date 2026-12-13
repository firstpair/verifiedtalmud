import VerifiedTalmud.Catalog

namespace Talmud.TwoResponses
open Catalog

/- SOURCE: Yoma 82b:2–3.
MODELING: Compare the reported response in Judah HaNasi's incident and nonresponse in the second narrative. No causal or medical interpretation is intended. -/

def twoResponses (p : Person) (first : Prop) (second : Prop) (uniform : Prop) := p=rabi ∧ (first ∧ ¬second ∧ (uniform → (first ↔ second)))

theorem criterion (first : Prop) (second : Prop) (uniform : Prop) (h : twoResponses rabi first second uniform) : ¬uniform := by
  unfold twoResponses at *
  grind

theorem consequence (first : Prop) (second : Prop) (uniform : Prop) (h : twoResponses rabi first second uniform) : ¬(first → second) := by
  unfold twoResponses at *
  grind

end Talmud.TwoResponses
