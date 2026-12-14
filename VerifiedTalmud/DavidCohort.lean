import VerifiedTalmud.Catalog

namespace Talmud.DavidCohort
open Catalog

/- SOURCE: Sanhedrin 49a:9.
MODELING: Take Rav's count of David's group and two universal descriptions, maternal origin and hairstyle. Use a disjoint partition of the group and do not infer a total for all David's descendants. -/

def report (speaker subject : Person) (a b c d : Nat) := speaker=rav ∧ subject=«king-david» ∧ a+b+c+d=400 ∧ a+b=400 ∧ a+c=400

theorem intersectionSize (both : Nat) (originOnly : Nat) (styleOnly : Nat) (neither : Nat) : report rav «king-david» both originOnly styleOnly neither → both=400 := by
  unfold report at *
  grind

theorem noResidualGroup (both : Nat) (originOnly : Nat) (styleOnly : Nat) (neither : Nat) : 0<originOnly+styleOnly+neither → ¬report rav «king-david» both originOnly styleOnly neither := by
  unfold report at *
  grind

end Talmud.DavidCohort
