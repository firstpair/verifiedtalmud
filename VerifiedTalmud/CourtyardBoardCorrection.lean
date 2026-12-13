import VerifiedTalmud.Catalog

namespace Talmud.CourtyardBoardCorrection
open Catalog

/- SOURCE: Eruvin 12b:14–15.
MODELING: Test Zeira's suggested any-width board against Yohanan's reported four-handbreadth minimum in the courtyard case. -/

def anyBoard (p : Person) (width : Nat) := p=«rav-zera» ∧ width>0

def required (p : Person) (width : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 4≤width

theorem rangeOfObjection (width : Nat) : anyBoard «rav-zera» width ∧ ¬required «rabbi-yochanan-b-napacha» width ↔ 1≤width ∧ width≤3 := by
  unfold anyBoard required at *
  grind

theorem repairThreshold (width : Nat) (extension : Nat) : anyBoard «rav-zera» width → ¬required «rabbi-yochanan-b-napacha» width → (required «rabbi-yochanan-b-napacha» (width+extension) ↔ 4-width≤extension) := by
  unfold anyBoard required at *
  grind

end Talmud.CourtyardBoardCorrection
