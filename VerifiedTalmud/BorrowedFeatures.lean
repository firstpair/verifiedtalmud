import VerifiedTalmud.Catalog

namespace Talmud.BorrowedFeatures
open Catalog

/- SOURCE: Chullin 21b:3–4.
MODELING: Ishmael uses the ordinance analogy for one shared feature. An additional word blocks unrestricted transfer of the second feature. Test this limited inference only. -/

def borrowedFeatures (p : Person) (analogy : Prop) (exception : Prop) (first : Prop) (second : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((analogy → first) ∧ (analogy → ¬exception → second))

theorem criterion (exception : Prop) (first : Prop) : borrowedFeatures «rabbi-yishmael-b-elisha» True exception first False ↔ first ∧ exception := by
  unfold borrowedFeatures at *
  grind

theorem consequence (first : Prop) (second : Prop) : borrowedFeatures «rabbi-yishmael-b-elisha» True False first second ↔ first ∧ second := by
  unfold borrowedFeatures at *
  grind

end Talmud.BorrowedFeatures
