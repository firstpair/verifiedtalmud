import VerifiedTalmud.Catalog

namespace Talmud.CanyonDepth
open Catalog

/- SOURCE: Eruvin 58b:2–5.
MODELING: Compare the baraita adduced by Abaye with Yosef’s first report for sloped ravines, and his alternate report in the vertical case. Assume inclusive depth limits and the same fifty-cubit width limit. -/

def span (p : Person) (vertical : Prop) (width depth : Nat) :=
  width≤50 ∧ (depth≤100 ∨ (p=«rav-yosef-b-chiyya» ∧ (depth≤2000 ∨ vertical)))

theorem slope (w d : Nat) : (span «rav-yosef-b-chiyya» False w d ∧ ¬span abaye False w d) ↔ w≤50 ∧ 100<d ∧ d≤2000 := by
  have h : abaye ≠ «rav-yosef-b-chiyya» := by decide
  unfold span
  grind

theorem plumb (w d : Nat) : (span «rav-yosef-b-chiyya» True w d ∧ ¬span «rav-yosef-b-chiyya» False w d) ↔ w≤50 ∧ 2000<d := by
  unfold span
  grind

end Talmud.CanyonDepth
