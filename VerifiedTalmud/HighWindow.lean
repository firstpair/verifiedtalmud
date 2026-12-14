import VerifiedTalmud.Catalog

namespace Talmud.HighWindow
open Catalog

/- SOURCE: Eruvin 76b:6.
MODELING: Isolate Rav Nahman’s height distinction, assuming adequate window dimensions and willing participants. Height uses the same convention for both settings. -/

def joint (p : Person) (height : Nat) (houses : Prop) := p=«rav-nachman-b-yaakov» ∧ (houses ∨ height≤10)

theorem distinctiveOpening (height : Nat) (houses : Prop) : joint «rav-nachman-b-yaakov» height houses ∧ ¬joint «rav-nachman-b-yaakov» height False ↔ houses ∧ 10<height := by
  unfold joint at *
  grind

theorem raisingTolerance (height : Nat) (raise : Nat) (houses : Prop) : joint «rav-nachman-b-yaakov» height houses → ¬houses → (¬joint «rav-nachman-b-yaakov» (height+raise) houses ↔ 10-height<raise) := by
  unfold joint at *
  grind

end Talmud.HighWindow
