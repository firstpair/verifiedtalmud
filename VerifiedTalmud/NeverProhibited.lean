import VerifiedTalmud.Catalog

namespace Talmud.NeverProhibited
open Catalog

/- SOURCE: Menachot 68b:15–16.
MODELING: Model the proposed restriction to goods explicitly released and Nahman bar Yitzhak's extension to first fruits never subject to the prohibition. -/

def limited (released : Prop) (valid : Prop) := valid → released

def argument (p : Person) (released : Prop) (neverBanned : Prop) (valid : Prop) := p=«rav-nahman-b-yitzhak» ∧ (released ∨ neverBanned → valid)

theorem effectOfTheStrongerCase (released : Prop) (neverBanned : Prop) (valid : Prop) : argument «rav-nahman-b-yitzhak» released neverBanned valid → neverBanned → ¬released → ¬limited released valid := by
  unfold limited argument at *
  grind

theorem ordinaryReleasedCase (released : Prop) (neverBanned : Prop) (valid : Prop) : valid → (limited released valid ∧ argument «rav-nahman-b-yitzhak» released neverBanned valid ↔ released) := by
  unfold limited argument at *
  grind

end Talmud.NeverProhibited
