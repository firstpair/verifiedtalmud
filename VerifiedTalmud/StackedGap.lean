import VerifiedTalmud.Catalog

namespace Talmud.StackedGap
open Catalog

/- SOURCE: Shabbat 98a:2–4.
MODELING: Test the challenges to Rav’s wagon account at six handbreadths per cubit. Three broad stacks use two positive internal gaps. Four edgewise stacks use three equal gaps. The width variable in the second case permits tapering. This tests spacing only. -/

def broad (p : Person) (x y : Nat) := p=rav ∧ 0<x ∧ 0<y ∧ 3*9+x+y=30
def edgewise (p : Person) (width gap : Nat) := p=rav ∧ 4*width+3*gap=30

theorem criterion (x y : Nat) (h : broad rav x y) : x<3 ∧ y<3 := by
  unfold broad at *; omega

theorem consequence (width gap : Nat) (h : edgewise rav width gap) : (width=6 → gap=2) ∧ (3≤gap ↔ width<6) := by
  unfold edgewise at *; omega

end Talmud.StackedGap
