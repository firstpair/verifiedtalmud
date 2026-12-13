import VerifiedTalmud.Catalog

namespace Talmud.FraternalError
open Catalog

/- SOURCE: Kiddushin 42b:2–5.
MODELING: Take Nahman’s ordinary movable-property division, no agent or judicial appraisal. Compare positive base v and absolute error e by cross multiplication. Exclude errors of measure. -/

def stands (p : Person) (v e : Nat) := p=«rav-nachman-b-yaakov» ∧ 6*e≤v
def repay (p : Person) (v e : Nat) := p=«rav-nachman-b-yaakov» ∧ 6*e=v

theorem low (v e : Nat) : stands «rav-nachman-b-yaakov» v e ∧ ¬repay «rav-nachman-b-yaakov» v e ↔ 6*e<v := by
  unfold stands repay at *
  grind

theorem crossing (v e : Nat) : stands «rav-nachman-b-yaakov» v e ∧ ¬stands «rav-nachman-b-yaakov» v (e+1) ↔ 6*e≤v ∧ v≤6*e+5 := by
  simp [stands]; omega

theorem edge (v e k : Nat) (h : repay «rav-nachman-b-yaakov» v e) (a : k>0) : stands «rav-nachman-b-yaakov» v e ∧ ¬stands «rav-nachman-b-yaakov» v (e+k) := by
  unfold stands repay at *
  grind

end Talmud.FraternalError
