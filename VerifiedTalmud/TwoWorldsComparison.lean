import VerifiedTalmud.Catalog

namespace Talmud.TwoWorldsComparison
open Catalog

/- SOURCE: Sanhedrin 101a:16.
MODELING: Take Rabbi Elazar ben Azarya's comparison as one of scope. Test additionally an additive comparison of benefit in arbitrary units with parental benefit confined to this world. No quantities asserted by the text. -/

def scope (p : Person) (presentTeacher : Nat) (presentParent : Nat) (futureTeacher : Nat) := p=«rabbi-elazar-b-azaryah» ∧ presentTeacher>0 ∧ presentParent>0 ∧ futureTeacher>0

def stronger (presentTeacher : Nat) (presentParent : Nat) (futureTeacher : Nat) := presentParent<presentTeacher+futureTeacher

theorem equalPresentBenefit (presentTeacher : Nat) (presentParent : Nat) (futureTeacher : Nat) : scope «rabbi-elazar-b-azaryah» presentTeacher presentParent futureTeacher → presentParent≤presentTeacher → stronger presentTeacher presentParent futureTeacher := by
  unfold scope stronger at *
  grind

theorem limitOfAdditiveReading (presentTeacher : Nat) (presentParent : Nat) (futureTeacher : Nat) : scope «rabbi-elazar-b-azaryah» presentTeacher presentParent futureTeacher → presentTeacher<presentParent → (stronger presentTeacher presentParent futureTeacher ↔ presentParent-presentTeacher<futureTeacher) := by
  unfold scope stronger at *
  grind

end Talmud.TwoWorldsComparison
