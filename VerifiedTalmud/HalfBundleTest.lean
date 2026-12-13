import VerifiedTalmud.Catalog

namespace Talmud.HalfBundleTest
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:8:1.
MODELING: Yose counts equal half-bundles in the reported case before Akiva. Hold the incoming bundle fixed and vary the number of ordinary bundles. -/

def liftable (p : Person) (ordinary : Nat) (heave : Nat) := p=«rabbi-yose-b-chalafta» ∧ 101*heave≤2*ordinary+2

theorem halfThreshold (ordinary : Nat) : liftable «rabbi-yose-b-chalafta» ordinary 1 ↔ 50≤ordinary := by
  unfold liftable at *
  grind

theorem wholeContrast (heave : Nat) : 0<heave → (liftable «rabbi-yose-b-chalafta» 50 heave ↔ heave=1) := by
  unfold liftable at *
  grind

end Talmud.HalfBundleTest
