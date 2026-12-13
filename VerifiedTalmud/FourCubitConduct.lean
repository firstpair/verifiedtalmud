import VerifiedTalmud.Catalog

namespace Talmud.FourCubitConduct
open Catalog

/- SOURCE: Kiddushin 31a:3.
MODELING: Compare the prohibition to a distinct personal practice for one continuous walk with fixed posture and covering. -/

def posture (p : Person) (length : Nat) (upright : Prop) := p=«rabbi-yehoshua-b-levi» ∧ upright ∧ length≥4

def cover (p : Person) (length : Nat) (bare : Prop) := p=«rav-huna-b-r-yehoshua» ∧ bare ∧ length≥4

theorem independentObservance (length : Nat) (upright : Prop) (bare : Prop) : posture «rabbi-yehoshua-b-levi» length upright ∧ ¬cover «rav-huna-b-r-yehoshua» length bare ↔ upright ∧ ¬bare ∧ 4≤length := by
  unfold posture cover at *
  grind

theorem firstJointBreach (length : Nat) (more : Nat) (upright : Prop) (bare : Prop) : upright → bare → (posture «rabbi-yehoshua-b-levi» (length+more) upright ∧ cover «rav-huna-b-r-yehoshua» (length+more) bare ↔ 4-length≤more) := by
  unfold posture cover at *
  grind

end Talmud.FourCubitConduct
