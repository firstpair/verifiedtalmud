import VerifiedTalmud.Catalog

namespace Talmud.OralInheritance
open Catalog

/- SOURCE: Bava Batra 139a:13–16.
MODELING: In Rava’s attempted proof, recovery from a husband would exclude purchaser treatment for the oral loan. The alternative reading does not establish recovery. -/

def oralInheritance (p : Person) (fromHusband : Prop) (heir : Prop) (recovery : Prop) := p=rava ∧ ((fromHusband → recovery) ∧ (recovery → heir))

theorem criterion (fromHusband : Prop) (heir : Prop) (recovery : Prop) (h : oralInheritance rava fromHusband heir recovery) (x : fromHusband) : heir := by
  unfold oralInheritance at *
  grind

theorem consequence (fromHusband : Prop) (recovery : Prop) : oralInheritance rava fromHusband False recovery ↔ ¬fromHusband ∧ ¬recovery := by
  unfold oralInheritance at *
  grind

end Talmud.OralInheritance
